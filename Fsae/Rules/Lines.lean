import Fsae.Rules.Floor

/-!
# Lines and hoses (`systems.json`, `lines`)

A line is every point within half its outer diameter of its centreline, straight between the points of
`path`. Clearances to boxes are bounded exactly run by run; a run the first bound does not settle is
halved, up to six times. These checks read the lines only: the parts drawn as boxes are `layout-check`'s.
-/

namespace Fsae

def carLines (d : Design) : List SystemLine :=
  match d.systems with
  | some s => s.lines
  | none => []

def linesOf (d : Design) (ss : List LineSystem) : List SystemLine := (carLines d).filter fun l => ss.contains l.system

def brakeSystems : List LineSystem := [.brakeFront, .brakeRear]
def fuelSystems : List LineSystem := [.fuelSupply, .fuelReturn, .fuelVent]
def coolantSystems : List LineSystem := [.coolant, .coolantVent]

def SystemLine.r (l : SystemLine) : Rat := l.odMm / 2
def SystemLine.runs (l : SystemLine) : List (Vec3 × Vec3) := l.path.zip l.path.tail

/-- Undetermined with no such line. -/
def onLines (ls : List SystemLine) (f : SystemLine → Tri) : Tri := if ls.isEmpty then .unknown else Tri.all ls f

def onLinesFindings (what : String) (ls : List SystemLine) (f : SystemLine → List Finding) : List Finding :=
  if ls.isEmpty then [{ subject := what, verdict := .unknown, detail := "no such line (use systems.json)" }]
  else ls.flatMap f

/-! ## Clearance from a line to a box -/

/-- Clearance `c` from the box to the outside of a run of radius `r`, halving the run while undetermined. -/
def runClearTri (c : Rat) (bx : Box) (r : Rat) : Nat → Vec3 → Vec3 → Tri
  | 0, a, b => tubeClearTri c bx a b r
  | k + 1, a, b =>
    match tubeClearTri c bx a b r with
    | .unknown => (runClearTri c bx r k a (lerp a b (1 / 2))).and (runClearTri c bx r k (lerp a b (1 / 2)) b)
    | t => t

def lineClearTri (c : Rat) (p : Part) (l : SystemLine) : Tri :=
  Tri.all l.runs fun s => runClearTri c (pedalBoxOf p) l.r 6 s.1 s.2

/-- A lower bound on the squared distance from the box to the run, for messages. -/
def runGap2 (bx : Box) : Nat → Vec3 → Vec3 → Rat
  | 0, a, b => boxDist2 bx (segBox a b)
  | k + 1, a, b => min (runGap2 bx k a (lerp a b (1 / 2))) (runGap2 bx k (lerp a b (1 / 2)) b)

def lineGapF (p : Part) (l : SystemLine) : Float :=
  let gs := l.runs.map fun s => runGap2 (pedalBoxOf p) 6 s.1 s.2
  (ratF (gs.foldl min (gs.headD 0))).sqrt - ratF l.r

def clearTriOf (c : Rat) (ls : List SystemLine) (ps : List Part) : Tri :=
  if ps.isEmpty then .unknown else onLines ls fun l => Tri.all ps fun p => lineClearTri c p l

def clearFindings (what : String) (c : Rat) (ls : List SystemLine) (ps : List Part) : List Finding :=
  if ps.isEmpty then [{ subject := what, verdict := .unknown, detail := "no such part in the layout" }]
  else onLinesFindings what ls fun l =>
    let near := ps.filter fun p => lineClearTri c p l != .yes
    if near.isEmpty then [{ subject := l.id, verdict := .yes, detail := s!"at least {fmt3 c} mm from every such part" }]
    else near.map fun p =>
      { subject := s!"{l.id} to {p.name}", verdict := lineClearTri c p l,
        detail := s!"gap about {fmtF3 (lineGapF p l)} mm (at least {fmt3 c})" }

def L_T_1_6_3 : CheckEntry where
  id := "T.1.6.3"
  statement := "every coolant line, the coolant catch can's vent hose included, has an air gap of at least 25 mm " ++
    "(T.1.6.3.b; no contact, T.1.6.3.a) to the seat and to every firewall and floor closeout box; radiation " ++
    "shielding (T.1.6.3.c) and other surfaces need evidence"
  decide d := clearTriOf 25 (linesOf d coolantSystems) (d.parts.filter contactPlace)
  explain d := clearFindings "coolant lines" 25 (linesOf d coolantSystems) (d.parts.filter contactPlace)

def heatSensitive : List LineSystem := brakeSystems ++ fuelSystems ++ [.oilVent]

def L_IC_7_1_1 : CheckEntry where
  id := "IC.7.1.1"
  statement := "every fuel, oil and brake line has an air gap of at least 25 mm (T.1.6.3.b) to every exhaust box; " ++
    "radiation shielding (T.1.6.3.c) needs evidence"
  decide d := clearTriOf 25 (linesOf d heatSensitive) (exhausts d)
  explain d := clearFindings "fuel, oil and brake lines" 25 (linesOf d heatSensitive) (exhausts d)

def L_IC_3_3_1_c : CheckEntry where
  id := "IC.3.3.1.c"
  statement := "the throttle cable is at least 50 mm from every exhaust box; that it is out of the exhaust stream needs evidence"
  decide d := clearTriOf 50 (linesOf d [.throttleCable]) (exhausts d)
  explain d := clearFindings "throttle cable" 50 (linesOf d [.throttleCable]) (exhausts d)

/-! ## Lower surface of the chassis -/

/-- No point of the line is below the lowest point of the structural tubes. -/
def aboveChassisTri (d : Design) (l : SystemLine) : Tri :=
  Tri.all l.path fun p => Interval.leTri (bottomI d (structural d)) (p.z - l.r)

def lowTri (d : Design) (ls : List SystemLine) : Tri :=
  if (structural d).isEmpty then .unknown else onLines ls (aboveChassisTri d)

def lowFindings (d : Design) (what : String) (ls : List SystemLine) : List Finding :=
  if (structural d).isEmpty then [{ subject := what, verdict := .unknown, detail := "no structural tubes (use --frame)" }]
  else onLinesFindings what ls fun l =>
    let z := leastOf (l.path.map (·.z)) - l.r
    let L := bottomI d (structural d)
    [{ subject := l.id, verdict := aboveChassisTri d l,
       detail := s!"lowest point z = {fmt3 z}, chassis lower surface z = {fmtI L} (must be no lower)",
       value := some (ratF (z - L.mid)), bound := some (.atLeast 0), unit := "mm" }]

def L_T_3_1_9 : CheckEntry where
  id := "T.3.1.9"
  statement := "no point of any brake line, the hoses to the wheels included, is below the lowest point of the " ++
    "structural tubes' surface (the chassis's lower surface)"
  decide d := lowTri d (linesOf d brakeSystems)
  explain d := lowFindings d "brake lines" (linesOf d brakeSystems)

def L_F_9_1_2 : CheckEntry where
  id := "F.9.1.2"
  statement := "no point of any fuel line, vent lines included, is below the lowest point of the structural tubes' " ++
    "surface (the chassis's lower surface)"
  decide d := lowTri d (linesOf d fuelSystems)
  explain d := lowFindings d "fuel lines" (linesOf d fuelSystems)

/-! ## F.9.1.1.a fuel lines in the Primary Structure -/

/-- The box around a run and its radius. -/
def runPart (a b : Vec3) (r : Rat) : Part :=
  { name := "", role := .other,
    min := ⟨min a.x b.x - r, min a.y b.y - r, min a.z b.z - r⟩, max := ⟨max a.x b.x + r, max a.y b.y + r, max a.z b.z + r⟩ }

/-- `f` holds of the run, or of the pieces it is halved into. -/
def runAll (f : Vec3 → Vec3 → Bool) : Nat → Vec3 → Vec3 → Bool
  | 0, a, b => f a b
  | k + 1, a, b => f a b || (runAll f k a (lerp a b (1 / 2)) && runAll f k (lerp a b (1 / 2)) b)

def lineInBay (s : SIS) (l : SystemLine) : Bool :=
  l.runs.all fun ab => runAll (fun a b => inBay s (runPart a b l.r)) 6 ab.1 ab.2

/-- A path point beside the bay, below the upper tubes: outside every chassis tube there, left or right. -/
def outsideAt (d : Design) (s : SIS) (p : Vec3) : Bool :=
  let e := sideEdges d s.xlo s.xhi
  decide (s.xlo ≤ p.x ∧ p.x ≤ s.xhi ∧ p.z < s.topMin ∧ p.z < s.topMax) &&
    (decide (s.yhi p.x < p.y ∧ greatestOf e < p.y) || decide (p.y < s.ylo p.x ∧ p.y < leastOf e))

/-- The first end of a run that is outside the bay as above. -/
def outsidePoint (d : Design) (s : SIS) (l : SystemLine) : Option Vec3 :=
  (l.runs.flatMap fun ab => [ab.1, ab.2]).find? (outsideAt d s)

def lineBayTri (d : Design) (s : SIS) (l : SystemLine) : Tri :=
  if lineInBay s l then .yes
  else if decide (0 ≤ l.r) && (outsidePoint d s l).isSome then .no else .unknown

def L_F_9_1_1_a : CheckEntry where
  id := "F.9.1.1.a"
  statement := "every point of every fuel line, vent lines included, below the top of the upper side impact tubes is in " ++
    "the side impact bay (as for the boxes). A line with a path point beside the bay, below the upper tubes and outside " ++
    "every chassis tube, fails; one elsewhere, such as behind the Main Hoop, is undetermined"
  decide d := match sis? d with
    | some s => onLines (linesOf d fuelSystems) (lineBayTri d s)
    | none => .unknown
  explain d := match sis? d with
    | some s => onLinesFindings "fuel lines" (linesOf d fuelSystems) fun l =>
      [{ subject := l.id, verdict := lineBayTri d s l,
         detail := match lineBayTri d s l, outsidePoint d s l with
          | .yes, _ => "inside the side impact bay, or above the upper side impact tubes"
          | .no, some p => s!"outside the structure at ({fmt3 p.x}, {fmt3 p.y}, {fmt3 p.z}), below the upper side impact tubes"
          | _, _ => s!"some of it is not in the bay (x {fmt3 s.xlo}..{fmt3 s.xhi}); other Primary Structure regions need evidence" }]
    | none => [{ subject := "side impact bay", verdict := .unknown, detail := "needs the four straight side impact tubes" }]

/-! ## T.5.2.2.d lines below the chain -/

/-- No part of the run is below the guard's top within its plan rectangle. -/
def lineClearOfShield (g : Part) (l : SystemLine) : Bool :=
  l.runs.all fun ab => runAll (fun a b => !belowShield g (runPart a b l.r)) 6 ab.1 ab.2

def L_T_5_2_2_d : CheckEntry where
  id := "T.5.2.2.d"
  statement := "no line (fuel, brake, coolant, oil, cable, wiring) has a point below a chainGuard box's top within the box's " ++
    "plan rectangle; if one has, the shield must cover the chain's bottom, which needs evidence. Lines that are not drawn need evidence"
  decide d := if (guards d).isEmpty || (carLines d).isEmpty then .unknown
    else if (guards d).all fun g => (carLines d).all (lineClearOfShield g) then .yes else .unknown
  explain d :=
    if (guards d).isEmpty then [{ subject := "chain guard", verdict := .unknown, detail := "no part is tagged chainGuard" }]
    else onLinesFindings "lines" (carLines d) fun l =>
      ((guards d).filter fun g => !lineClearOfShield g l).map fun g =>
        { subject := s!"{l.id} below {g.name}", verdict := .unknown,
          detail := "passes below the guard's top within its plan: show that it is clear of the chain or that the shield " ++
            "covers the chain's bottom" }

/-! ## T.5.6.5 coolant catch can vent -/

/-- The hose starts at the can, is at least 3 mm inside and ends at or below the chassis's lowest node. -/
def ventsCan (d : Design) (can : Part) (l : SystemLine) : Bool :=
  decide (3 ≤ l.idMm) &&
    (match l.path.head? with
     | some p => decide (dist2 p (clampBox (pedalBoxOf can) p) ≤ l.r ^ 2)
     | none => false) &&
    (match l.path.getLast? with
     | some p => (chassisNodes d).all fun n => decide (p.z ≤ n.z)
     | none => false)

def L_T_5_6_5 : CheckEntry where
  id := "T.5.6.5"
  statement := "every coolant catch can box has a coolantVent line that starts at it (within half the hose's outer " ++
    "diameter), has an inner diameter of at least 3 mm and ends at or below the chassis's lowest node"
  decide d :=
    if (chassisNodes d).isEmpty || (cansFor d [.coolant]).isEmpty || (linesOf d [.coolantVent]).isEmpty then .unknown
    else Tri.ofBool ((cansFor d [.coolant]).all fun c => (linesOf d [.coolantVent]).any (ventsCan d c))
  explain d :=
    if (chassisNodes d).isEmpty || (cansFor d [.coolant]).isEmpty || (linesOf d [.coolantVent]).isEmpty then
      [{ subject := "coolant catch can vent", verdict := .unknown, detail := "needs a frame, a coolant catch can and a coolantVent line" }]
    else (cansFor d [.coolant]).map fun c =>
      { subject := c.name, verdict := Tri.ofBool ((linesOf d [.coolantVent]).any (ventsCan d c)),
        detail := "vent hoses: " ++ ", ".intercalate ((linesOf d [.coolantVent]).map fun l =>
          s!"{l.id}: inner diameter {fmt3 l.idMm}, ends at z {(l.path.getLast?.map fun p => fmt3 p.z).getD "?"}") }

/-! ## T.1.8 firewalls -/

/-- The point is within `m` of the run's centreline. -/
def nearRun (p : Vec3) (m : Rat) (ab : Vec3 × Vec3) : Bool :=
  decide (dist2 p (lerp ab.1 ab.2 (projT ab.1 ab.2 p)) ≤ m ^ 2)

/-- A grommet at this firewall: within 1 mm of the box and of the line's centreline, and within the hose's radius
plus 1 mm of this run (a line that bends beside the firewall passes it once, though both runs touch the box). -/
def grommetOn (w : Part) (l : SystemLine) (ab : Vec3 × Vec3) : Bool :=
  l.grommets.any fun g => decide (g.firewall = w.name) &&
    decide (dist2 g.at_ (clampBox (pedalBoxOf w) g.at_) ≤ 1) && l.runs.any (nearRun g.at_ 1) && nearRun g.at_ (l.r + 1) ab

def passTri (w : Part) (l : SystemLine) (ab : Vec3 × Vec3) : Tri :=
  (runClearTri 0 (pedalBoxOf w) l.r 6 ab.1 ab.2).or (Tri.ofBool (grommetOn w l ab))

/-- A floor closeout's box may be the envelope of a sloped panel, so a line in it without a grommet is undetermined. -/
def floorPassTri (w : Part) (l : SystemLine) (ab : Vec3 × Vec3) : Tri := (passTri w l ab).softenNo true

def grommetTri (d : Design) (l : SystemLine) : Tri :=
  (Tri.all (partsWith d .firewall) fun w => Tri.all l.runs (passTri w l)).and
    (Tri.all (partsWith d .floorCloseout) fun w => Tri.all l.runs (floorPassTri w l))

def L_T_1_8_6_d : CheckEntry where
  id := "T.1.8.6.d"
  statement := "every straight run of a line that enters a firewall or floorCloseout box has a grommet naming that box, at a point " ++
    "within 1 mm of the box and of the line's centreline, and within the line's radius plus 1 mm of that run. A missing grommet fails at a " ++
    "firewall and is undetermined at a floor closeout, whose box may be the envelope of a sloped panel; lines that are not drawn, and " ++
    "that the grommet seals, need evidence"
  decide d := if (partsWith d .firewall).isEmpty then .unknown else onLines (carLines d) (grommetTri d)
  explain d :=
    if (partsWith d .firewall).isEmpty then [{ subject := "firewall", verdict := .unknown, detail := "no part is tagged firewall" }]
    else onLinesFindings "lines" (carLines d) fun l => (partsWith d .firewall ++ partsWith d .floorCloseout).filterMap fun w =>
      if (Tri.all l.runs fun ab => runClearTri 0 (pedalBoxOf w) l.r 6 ab.1 ab.2) == .yes then none
      else
        let v := Tri.all l.runs (if w.role == .floorCloseout then floorPassTri w l else passTri w l)
        some { subject := s!"{l.id} through {w.name}", verdict := v,
               detail := if v == .yes then "grommet at the crossing" else "no grommet at the crossing" }

def firewallSystems : List LineSystem := fuelSystems ++ coolantSystems ++ [.oilVent]

/-- Every fuel, coolant and engine box and every fuel, coolant and oil line is behind `w`'s rear face. -/
def allBehind (d : Design) (w : Part) : Bool :=
  (d.parts.all fun p => !hazardousRoles.contains p.role || decide (p.max.x ≤ w.min.x)) &&
    (linesOf d firewallSystems).all fun l => l.path.all fun p => decide (p.x + l.r ≤ w.min.x)

def L_T_1_8_1_a : CheckEntry where
  id := "T.1.8.1.a"
  statement := "every engine, fuel system and coolant box, and every fuel, coolant and oil line, is wholly behind the " ++
    "rear face of one firewall box that is behind the seat, at least as wide as it, with its bottom edge on a floor " ++
    "closeout box; otherwise undetermined. That the firewall covers the compartment's full section, and lithium " ++
    "batteries, need evidence"
  decide d := match d.part? .seat with
    | some seat => if (linesOf d firewallSystems).isEmpty then .unknown
      else if (closers d seat).any (allBehind d) then .yes else .unknown
    | none => .unknown
  explain d := match d.part? .seat with
    | some seat =>
      if (closers d seat).isEmpty then [{ subject := "firewall", verdict := .unknown, detail := "no firewall behind the seat closes at the floor" }]
      else (closers d seat).map fun w =>
        let ps := (d.parts.filter fun p => hazardousRoles.contains p.role && !decide (p.max.x ≤ w.min.x)).map (·.name)
        let ls := ((linesOf d firewallSystems).filter fun l => !l.path.all fun p => decide (p.x + l.r ≤ w.min.x)).map (·.id)
        { subject := w.name, verdict := if allBehind d w then .yes else .unknown,
          detail := if (ps ++ ls).isEmpty then "everything listed is behind it" else "not wholly behind it: " ++ ", ".intercalate (ps.eraseDups ++ ls) }
    | none => [{ subject := "seat", verdict := .unknown, detail := "no part is tagged seat" }]

/-! ## Materials, fittings and clamps -/

def constructionStr : LineConstruction → String
  | .steelTube => "steelTube" | .stainlessBraidedPtfe => "stainlessBraidedPtfe" | .metalBraidedHose => "metalBraidedHose"
  | .reinforcedRubberHose => "reinforcedRubberHose" | .rubberHose => "rubberHose" | .plasticTube => "plasticTube"
  | .steelBowdenCable => "steelBowdenCable" | .sheathedCopperCable => "sheathedCopperCable" | .other => "other"
def fittingsStr : Option LineFittings → String
  | some .threaded => "threaded" | some .barbed => "barbed" | some .beadedTube => "beadedTube" | some .connector => "connector"
  | some .other => "other" | none => "not given"
def clampsStr : Option LineClamps → String
  | some .fuelLine => "fuelLine" | some .constantTension => "constantTension" | some .wormGear => "wormGear"
  | some .other => "other" | none => "not given"

def specEntry (id stmt what : String) (ss : List LineSystem) (f : SystemLine → Tri) : CheckEntry where
  id := id
  statement := stmt
  decide d := onLines (linesOf d ss) f
  explain d := onLinesFindings what (linesOf d ss) fun l =>
    [{ subject := l.id, verdict := f l,
       detail := s!"construction {constructionStr l.construction}, fittings {fittingsStr l.fittings}, clamps {clampsStr l.clamps}" }]

/-- Steel tube and armoured hose are not unarmoured plastic; plastic tube is; other kinds are not shown. -/
def notPlasticBrake (l : SystemLine) : Tri :=
  match l.construction with
  | .steelTube | .stainlessBraidedPtfe | .metalBraidedHose => .yes
  | .plasticTube => .no
  | _ => .unknown

def L_T_3_1_7 : CheckEntry := specEntry "T.3.1.7"
  "every brake line is steel tube, stainless braided PTFE hose or metal braided hose; plastic tube fails" "brake lines"
  brakeSystems notPlasticBrake

def notPlasticFuel (l : SystemLine) : Tri :=
  match l.construction with
  | .steelTube | .stainlessBraidedPtfe | .metalBraidedHose | .reinforcedRubberHose | .rubberHose => .yes
  | .plasticTube => .no
  | _ => .unknown

def L_IC_5_7_3 : CheckEntry := specEntry "IC.5.7.3"
  "every fuel supply and return line is metal or rubber, not plastic tube" "fuel supply and return lines"
  [.fuelSupply, .fuelReturn] notPlasticFuel

def isRubber (l : SystemLine) : Bool := l.construction == .reinforcedRubberHose || l.construction == .rubberHose

/-- Rubber fuel hose: bulb or barbed fittings, and clamps made for fuel lines. -/
def rubberFuelTri (l : SystemLine) : Tri :=
  if isRubber l then
    (match l.fittings with
     | some .barbed | some .beadedTube => Tri.yes
     | some .threaded | some .connector => .no
     | _ => .unknown).and
    (match l.clamps with
     | some .fuelLine => .yes
     | some .other | none => .unknown
     | _ => .no)
  else if l.construction == .other then .unknown else .yes

def L_IC_5_7_4 : CheckEntry := specEntry "IC.5.7.4"
  ("every rubber fuel line, vent lines included, has barbed or beadedTube (annular bulb) fittings (a) and fuelLine clamps: " ++
   "full 360° wrap, nut and bolt, rolled edges (b); lines that are not rubber meet this") "fuel lines" fuelSystems rubberFuelTri

def noWormTri (l : SystemLine) : Tri :=
  match l.clamps with
  | some .wormGear => .no
  | some .other => .unknown
  | some _ => .yes
  | none => if l.fittings = some .threaded then .yes else .unknown

def L_IC_5_7_5 : CheckEntry := specEntry "IC.5.7.5"
  "no fuel line, vent lines included, has a wormGear clamp; a line without threaded fittings must declare its clamps" "fuel lines"
  fuelSystems noWormTri

/-- Metal braided hose with threaded fittings, or reinforced rubber hose with abrasion protection. A steel tube is not flexible. -/
def flexibleFuelTri (l : SystemLine) : Tri :=
  match l.construction with
  | .steelTube => .yes
  | .stainlessBraidedPtfe | .metalBraidedHose =>
    (match l.fittings with
     | some .threaded => .yes
     | some .barbed | some .beadedTube | some .connector => .no
     | _ => .unknown)
  | .reinforcedRubberHose =>
    (match l.abrasionProtected with
     | some true => .yes
     | some false => .no
     | none => .unknown)
  | .rubberHose | .plasticTube => .no
  | _ => .unknown

def L_IC_6_1_1 : CheckEntry := specEntry "IC.6.1.1"
  ("every fuel line, vent lines included, is metal braided hose with threaded fittings, reinforced rubber hose declared " ++
   "abrasionProtected, or rigid steel tube") "fuel lines" fuelSystems flexibleFuelTri

/-! ## Vent lines -/

def L_IC_5_6_2 : CheckEntry where
  id := "IC.5.6.2"
  statement := "every fuel vent line declares checkValve true (false fails); that the valve is fitted and holds when " ++
    "inverted needs evidence"
  decide d := onLines (linesOf d [.fuelVent]) fun l => match l.checkValve with
    | some b => Tri.ofBool b
    | none => .unknown
  explain d := onLinesFindings "fuel vent" (linesOf d [.fuelVent]) fun l =>
    [{ subject := l.id, verdict := (match l.checkValve with
        | some b => Tri.ofBool b
        | none => .unknown),
       detail := match l.checkValve with
        | some true => "check valve declared"
        | some false => "declared without a check valve"
        | none => "no checkValve given" }]

/-- The box is beside `p` (its x and z ranges contain the point's). -/
def besideAt (b : Part) (p : Vec3) : Bool :=
  decide (b.min.x ≤ p.x ∧ p.x ≤ b.max.x ∧ b.min.z ≤ p.z ∧ p.z ≤ b.max.z)

/-- At the end point the bodywork is between the hose and the centre plane, and none is outboard of it. -/
def exitsLeft (bs : List Part) (p : Vec3) (r : Rat) : Bool :=
  (bs.any fun b => besideAt b p && decide (0 ≤ b.min.y) && decide (b.max.y ≤ p.y - r)) &&
    bs.all fun b => !besideAt b p || decide (b.max.y ≤ p.y - r)
def exitsRight (bs : List Part) (p : Vec3) (r : Rat) : Bool :=
  (bs.any fun b => besideAt b p && decide (b.max.y ≤ 0) && decide (p.y + r ≤ b.min.y)) &&
    bs.all fun b => !besideAt b p || decide (p.y + r ≤ b.min.y)

def exitsOutside (d : Design) (l : SystemLine) : Bool :=
  match l.path.getLast? with
  | some p => exitsLeft (partsWith d .bodywork) p l.r || exitsRight (partsWith d .bodywork) p l.r
  | none => false

def L_IC_5_6_3 : CheckEntry where
  id := "IC.5.6.3"
  statement := "the last point of every fuel vent line's path is outside the bodywork, sideways: at its x and z a bodywork " ++
    "box lies between the whole hose and the centre plane, and no bodywork box lies level with or outboard of it; any " ++
    "other exit is undetermined"
  decide d := onLines (linesOf d [.fuelVent]) fun l => if exitsOutside d l then .yes else .unknown
  explain d := onLinesFindings "fuel vent" (linesOf d [.fuelVent]) fun l =>
    [{ subject := l.id, verdict := if exitsOutside d l then .yes else .unknown,
       detail := match l.path.getLast? with
        | some p => s!"ends at ({fmt3 p.x}, {fmt3 p.y}, {fmt3 p.z})" ++ (if exitsOutside d l then ", outside the bodywork" else "; not shown to be outside the bodywork")
        | none => "no path" }]

/-! ## Evidence -/

def L_IC_3_3_1_a : CheckEntry := evidenceEntry "IC.3.3.1.a" "the throttle cable or rod operates smoothly: evidence"
def L_IC_3_3_1_b : CheckEntry := evidenceEntry "IC.3.3.1.b" "the throttle cable or rod cannot bind or stick: evidence"
def L_IC_3_3_1_d : CheckEntry := evidenceEntry "IC.3.3.1.d" "the driver's foot cannot bend or kink the throttle cable or rod: evidence"
def L_IC_5_6_1 : CheckEntry := evidenceEntry "IC.5.6.1" "the vents do not spill fuel in hard cornering or acceleration: evidence"
def L_IC_5_7_1 : CheckEntry := evidenceEntry "IC.5.7.1" "fuel lines are securely attached to the vehicle or engine: evidence"
def L_IC_5_7_2 : CheckEntry := evidenceEntry "IC.5.7.2"
  "fuel lines are shielded from rotating equipment failure and collision damage: evidence"

def lineChecks : List CheckEntry := [
  L_T_1_6_3, L_IC_7_1_1, L_IC_3_3_1_a, L_IC_3_3_1_b, L_IC_3_3_1_c, L_IC_3_3_1_d, L_T_3_1_7, L_T_3_1_9, L_F_9_1_1_a, L_F_9_1_2,
  L_IC_5_6_1, L_IC_5_6_2, L_IC_5_6_3, L_IC_5_7_1, L_IC_5_7_2, L_IC_5_7_3, L_IC_5_7_4, L_IC_5_7_5, L_IC_6_1_1,
  L_T_5_2_2_d, L_T_5_6_5, L_T_1_8_1_a, L_T_1_8_6_d]

end Fsae
