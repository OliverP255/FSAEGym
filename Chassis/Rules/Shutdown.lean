import Chassis.Rules.Aero

/-!
# Shutdown Circuit: IC.9, T.3.3, T.9.4

A net is live when it is a source's positive net, or is reached from a live net
through a fuse, a closed switch contact, the contacts of a relay whose coil net
is live, or (as the worst case: any output may be on) the outputs of a
controller whose supply is live. Every conductor conducts both ways. The live
set is the least fixpoint, computed by iteration and then checked closed under
these rules, which makes it exact.

Liveness only grows as contacts close, so "with component X open" is checked in
the state where X is open and every other switch is closed: that state's live
set contains every other state's. "Disconnect power to" a load: its supply net
is not live.
-/

namespace Chassis

/-! ## Live nets -/

/-- The far nets of contact pairs that have one end in `S`. -/
def pairAdd (S : List String) (p : String × String) : List String :=
  (if S.contains p.1 then [p.2] else []) ++ (if S.contains p.2 then [p.1] else [])

/-- Nets one step from `S`: through fuses, switches closed in `closed`, relays whose coil is in `S`
(when `rOn`), and controller outputs (when `cOn`). -/
def stepAdd (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) (S : List String) : List String :=
  c.fuses.flatMap (fun f => pairAdd S (f.a, f.b)) ++
  (c.switches.filter (fun s => closed s.id)).flatMap (fun s => s.contacts.flatMap (pairAdd S)) ++
  (if rOn then (c.relays.filter (fun r => S.contains r.coil)).flatMap (fun r => r.contacts.flatMap (pairAdd S))
   else []) ++
  (if cOn then (c.controllers.filter (fun k => S.contains k.supply)).flatMap (·.outputs) else [])

def srcNets (c : Circuit) : List String := c.sources.map (·.positive)

def step (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) (S : List String) : List String :=
  S ++ (stepAdd c closed rOn cOn S).filter (fun n => !S.contains n)

def iterLive (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) : Nat → List String → List String
  | 0, S => S
  | n + 1, S => iterLive c closed rOn cOn n (step c closed rOn cOn S)

/-- Every net named in the circuit. -/
def allNets (c : Circuit) : List String :=
  srcNets c ++ c.fuses.flatMap (fun f => [f.a, f.b]) ++
  c.switches.flatMap (fun s => s.contacts.flatMap fun p => [p.1, p.2]) ++
  c.relays.flatMap (fun r => r.coil :: r.contacts.flatMap fun p => [p.1, p.2]) ++
  c.controllers.flatMap (fun k => k.supply :: k.outputs) ++ c.loads.map (·.supply)

def liveSet (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) : List String :=
  iterLive c closed rOn cOn ((allNets c).length + 1) (srcNets c)

/-- `S` holds the sources and everything one step from it. -/
def closedUnder (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) (S : List String) : Bool :=
  (srcNets c).all S.contains && (stepAdd c closed rOn cOn S).all S.contains

/-- The live set, when it is shown to be the least fixpoint. -/
def live? (c : Circuit) (closed : String → Bool) (rOn cOn : Bool) : Option (List String) :=
  let S := liveSet c closed rOn cOn
  if closedUnder c closed rOn cOn S then some S else none

/-- Every switch closed except `x`. -/
def openOnly (x : String) : String → Bool := fun i => i != x

/-! ## Components -/

def isShutdownKind : SwitchKind → Bool
  | .primaryMasterSwitch | .cockpitMainSwitch | .brakeOverTravelSwitch | .inertiaSwitch | .bspd => true
  | _ => false

def comps (c : Circuit) : List CSwitch := c.switches.filter (isShutdownKind ·.kind)
def switchesOf (c : Circuit) (k : SwitchKind) : List CSwitch := c.switches.filter (·.kind == k)
def loadsOf (c : Circuit) (ks : List LoadKind) : List CLoad := c.loads.filter (ks.contains ·.kind)

/-- With `x` open (every other switch closed), none of `nets` is live. -/
def cutTri (c : Circuit) (x : CSwitch) (nets : List String) : Tri :=
  match live? c (openOnly x.id) true true with
  | some S => Tri.ofBool (nets.all (!S.contains ·))
  | none => .unknown

def withCircuit (d : Design) (f : Circuit → Tri) : Tri :=
  match d.circuit with
  | some c => f c
  | none => .unknown

def noCircuit : List Finding :=
  [{ subject := "circuit", verdict := .unknown, detail := "no circuit given (--circuit)" }]

def liveNames (c : Circuit) (x : CSwitch) (nets : List String) : String :=
  match live? c (openOnly x.id) true true with
  | some S => match nets.filter S.contains with
    | [] => "none live"
    | l => "live: " ++ ", ".intercalate l
  | none => "the live set was not shown to be a fixpoint"

def cutFindings (c : Circuit) (xs : List CSwitch) (nets : List String) : List Finding :=
  xs.map fun x =>
    { subject := s!"{x.id} open", verdict := cutTri c x nets,
      detail := s!"loads' supply nets {nets}: " ++ liveNames c x nets }

/-! ## IC.9.1.1 components -/

def needsBspd (c : Circuit) : Bool := !(loadsOf c [.electronicThrottle]).isEmpty

def componentsOK (c : Circuit) : Bool :=
  (switchesOf c .primaryMasterSwitch).length == 1 && (switchesOf c .cockpitMainSwitch).length == 1 &&
    (switchesOf c .brakeOverTravelSwitch).length == 1 && (!needsBspd c || !(switchesOf c .bspd).isEmpty)

def IC_9_1_1 : CheckEntry where
  id := "IC.9.1.1"
  statement := "the circuit has exactly one Primary Master Switch, one Cockpit Main Switch and one Brake Over Travel " ++
    "Switch, and (when an electronicThrottle load is drawn) at least one BSPD; Inertia Switches as used"
  decide d := withCircuit d fun c => Tri.ofBool (componentsOK c)
  explain d := match d.circuit with
    | none => noCircuit
    | some c =>
      [{ subject := "Shutdown Circuit", verdict := Tri.ofBool (componentsOK c),
         detail := s!"{(switchesOf c .primaryMasterSwitch).length} PMS, {(switchesOf c .cockpitMainSwitch).length} CMS, " ++
           s!"{(switchesOf c .brakeOverTravelSwitch).length} BOTS, {(switchesOf c .inertiaSwitch).length} inertia, " ++
           s!"{(switchesOf c .bspd).length} BSPD; electronic throttle drawn: {needsBspd c}" }]

/-! ## Opening the Shutdown Circuit -/

def protectedKinds : List LoadKind := [.fuelPump, .ignition, .injectors, .electronicThrottle]

def supplies (c : Circuit) (ks : List LoadKind) : List String := (loadsOf c ks).map (·.supply)

/-- A fuel pump and an ignition load are drawn, and every component in `xs`, opened alone, leaves no supply
of a load of kinds `ks` live. -/
def shutTri (c : Circuit) (xs : List CSwitch) (ks : List LoadKind) : Tri :=
  if (loadsOf c [.fuelPump]).isEmpty || (loadsOf c [.ignition]).isEmpty then .unknown
  else Tri.all xs fun x => cutTri c x (supplies c ks)

def shutEntry (id stmt : String) (xs : Circuit → List CSwitch) (ks : List LoadKind) : CheckEntry where
  id := id
  statement := stmt
  decide d := withCircuit d fun c => shutTri c (xs c) ks
  explain d := match d.circuit with
    | none => noCircuit
    | some c => if (loadsOf c [.fuelPump]).isEmpty || (loadsOf c [.ignition]).isEmpty then
        [{ subject := "loads", verdict := .unknown, detail := "needs a fuelPump and an ignition load" }]
      else if (xs c).isEmpty then
        [{ subject := "components", verdict := .yes, detail := "no such component is drawn: nothing to check" }]
      else cutFindings c (xs c) (supplies c ks)

def IC_9_2_1 : CheckEntry := shutEntry "IC.9.2.1"
  ("with any one Shutdown Circuit component open (PMS, CMS, BOTS, Inertia Switch, BSPD) and every other switch " ++
   "closed, no fuel pump, ignition, injector or electronic throttle load's supply net is live (controller " ++
   "outputs live whenever their supply is; this state covers every other switch position)") comps protectedKinds

def IC_9_2_2_a : CheckEntry := shutEntry "IC.9.2.2.a"
  ("the engine stops: with any one Shutdown Circuit component open, no fuel pump, ignition or injector load's " ++
   "supply net is live") comps [.fuelPump, .ignition, .injectors]

def IC_9_2_2_b : CheckEntry := shutEntry "IC.9.2.2.b"
  ("with any one Shutdown Circuit component open, no fuel pump, ignition or electronic throttle load's supply " ++
   "net is live") comps [.fuelPump, .ignition, .electronicThrottle]

def T_3_3_3 : CheckEntry := shutEntry "T.3.3.3"
  "with the BOTS open, no fuel pump, ignition, injector or electronic throttle load's supply net is live"
  (fun c => switchesOf c .brakeOverTravelSwitch) protectedKinds

def T_9_4_3_b : CheckEntry := shutEntry "T.9.4.3.b"
  ("with an Inertia Switch open, no fuel pump, ignition, injector or electronic throttle load's supply net is " ++
   "live (with no Inertia Switch this holds)") (fun c => switchesOf c .inertiaSwitch) protectedKinds

/-! ## IC.9.3.2 Primary Master Switch -/

def loadSupplies (c : Circuit) : List String := c.loads.map (·.supply)

/-- With the PMS open, only the sources' own nets are live, and no load's supply. -/
def pmsCutTri (c : Circuit) (p : CSwitch) : Tri :=
  match live? c (openOnly p.id) true true with
  | some S => Tri.ofBool (S.all fun n => (srcNets c).contains n && !(loadSupplies c).contains n)
  | none => .unknown

def onePms (c : Circuit) (f : CSwitch → Tri) : Tri :=
  match switchesOf c .primaryMasterSwitch with
  | [p] => f p
  | _ => .unknown

def pmsDetail (c : Circuit) (p : CSwitch) : String :=
  match live? c (openOnly p.id) true true with
  | some S => "live nets: " ++ ", ".intercalate S ++ s!"; source nets {srcNets c}"
  | none => "the live set was not shown to be a fixpoint"

def IC_9_3_2_a : CheckEntry where
  id := "IC.9.3.2.a"
  statement := "with the Primary Master Switch open and every other switch closed, the only live nets are the " ++
    "sources' own positive nets and no load's supply is live: all battery and alternator current passes it"
  decide d := withCircuit d fun c => onePms c (pmsCutTri c)
  explain d := match d.circuit with
    | none => noCircuit
    | some c => match switchesOf c .primaryMasterSwitch with
      | [p] =>
        [{ subject := s!"{p.id} open", verdict := pmsCutTri c p, detail := pmsDetail c p }]
      | _ => [{ subject := "PMS", verdict := .unknown, detail := "needs exactly one primaryMasterSwitch" }]

/-- Nets the sources reach through fuses alone. -/
def fuseOnly : String → Bool := fun _ => false

def pmsDirectTri (c : Circuit) (p : CSwitch) : Tri :=
  match live? c fuseOnly false false with
  | some S => Tri.ofBool (p.direct && !p.contacts.isEmpty && p.contacts.all fun q => S.contains q.1 || S.contains q.2)
  | none => .unknown

def IC_9_3_2_b : CheckEntry where
  id := "IC.9.3.2.b"
  statement := "the Primary Master Switch is a switch with direct actuation, and each of its contact pairs has a net " ++
    "the sources reach through fuses alone (no relay or controller between it and the sources)"
  decide d := withCircuit d fun c => onePms c (pmsDirectTri c)
  explain d := match d.circuit with
    | none => noCircuit
    | some c => match switchesOf c .primaryMasterSwitch with
      | [p] =>
        [{ subject := p.id, verdict := pmsDirectTri c p,
           detail := s!"actuation direct: {p.direct}; contacts {p.contacts}" }]
      | _ => [{ subject := "PMS", verdict := .unknown, detail := "needs exactly one primaryMasterSwitch" }]

/-! ## Declared switch properties -/

def oneOf (c : Circuit) (k : SwitchKind) (f : CSwitch → Tri) : Tri :=
  match switchesOf c k with
  | [x] => f x
  | _ => .unknown

def typeIn (ts : List SwitchType) (x : CSwitch) : Tri :=
  match x.type with
  | some t => Tri.ofBool (ts.contains t)
  | none => .unknown

def flagIs (b : Bool) (f : Option Bool) : Tri :=
  match f with
  | some v => Tri.ofBool (v == b)
  | none => .unknown

def declEntry (id stmt : String) (k : SwitchKind) (f : CSwitch → Tri) (show_ : CSwitch → String) : CheckEntry where
  id := id
  statement := stmt
  decide d := withCircuit d fun c => oneOf c k f
  explain d := match d.circuit with
    | none => noCircuit
    | some c => match switchesOf c k with
      | [x] => [{ subject := x.id, verdict := f x, detail := show_ x }]
      | _ => [{ subject := "switch", verdict := .unknown, detail := "needs exactly one such switch" }]

def typeName : Option SwitchType → String
  | some .pushPull => "pushPull" | some .pushRotate => "pushRotate" | some .flip => "flip"
  | some .rotary => "rotary" | some .other => "other" | none => "not declared"

def flagName : Option Bool → String
  | some true => "true" | some false => "false" | none => "not declared"

def triName : Tri → String
  | .yes => "yes" | .no => "no" | .unknown => "not shown"

def showType (x : CSwitch) : String := s!"type {typeName x.type}"

def IC_9_4_1_a : CheckEntry := declEntry "IC.9.4.1.a"
  "the Cockpit Main Switch is declared push-pull or push-rotate" .cockpitMainSwitch
  (typeIn [.pushPull, .pushRotate]) showType

def cmsDiameter (x : CSwitch) : Tri :=
  match x.diameterMm with
  | some r => Tri.ofBool (decide (24 ≤ r))
  | none => .unknown

def IC_9_4_1_b : CheckEntry := declEntry "IC.9.4.1.b"
  "the Cockpit Main Switch declares diameterMm of at least 24" .cockpitMainSwitch cmsDiameter
  (fun x => s!"diameterMm {(x.diameterMm.map fmt3).getD "not declared"}")

def botsSpst (x : CSwitch) : Tri := (Tri.ofBool (x.contacts.length == 1)).and (typeIn [.pushPull, .pushRotate, .flip] x)

def T_3_3_2_a : CheckEntry := declEntry "T.3.3.2.a"
  "the BOTS has one contact pair (single pole, single throw) and is declared push-pull, push-rotate or flip"
  .brakeOverTravelSwitch botsSpst (fun x => s!"{x.contacts.length} contact pair(s), " ++ showType x)

def T_3_3_2_b : CheckEntry := declEntry "T.3.3.2.b"
  "the BOTS declares latching true (holds when operated to OFF)" .brakeOverTravelSwitch
  (fun x => flagIs true x.latching) (fun x => s!"latching {flagName x.latching}")

def T_3_3_4 : CheckEntry := declEntry "T.3.3.4"
  "the BOTS declares driverResettable false" .brakeOverTravelSwitch
  (fun x => flagIs false x.driverResettable) (fun x => s!"driverResettable {flagName x.driverResettable}")

/-! ## T.3.3.5 analog BOTS circuit -/

/-- With every switch closed and no controller output live, both nets of every BOTS contact are live. -/
def botsFedTri (c : Circuit) (x : CSwitch) : Tri :=
  match live? c (fun _ => true) true false with
  | some S => Tri.ofBool (x.contacts.all fun q => S.contains q.1 && S.contains q.2)
  | none => .unknown

def T_3_3_5 : CheckEntry where
  id := "T.3.3.5"
  statement := "the BOTS works without controllers: with it open, no protected load's supply is live even with " ++
    "every controller output live (T.3.3.3's test), and with every switch closed and no controller output " ++
    "live, both nets of its contact are live (it is fed with no controller on the way)"
  decide d := withCircuit d fun c => oneOf c .brakeOverTravelSwitch fun x =>
    (shutTri c [x] protectedKinds).and (botsFedTri c x)
  explain d := match d.circuit with
    | none => noCircuit
    | some c => match switchesOf c .brakeOverTravelSwitch with
      | [x] =>
        [{ subject := x.id, verdict := (shutTri c [x] protectedKinds).and (botsFedTri c x),
           detail := s!"cut with controllers live: {triName (shutTri c [x] protectedKinds)}; fed with no " ++
             s!"controller: {triName (botsFedTri c x)}" }]
      | _ => [{ subject := "BOTS", verdict := .unknown, detail := "needs exactly one BOTS" }]

/-! ## T.9.4 Inertia Switch -/

def T_9_4_1 : CheckEntry where
  id := "T.9.4.1"
  modality := .should
  statement := "an IC vehicle should have an Inertia Switch: one is drawn"
  decide d := withCircuit d fun c => Tri.ofBool (!(switchesOf c .inertiaSwitch).isEmpty)
  explain d := match d.circuit with
    | none => noCircuit
    | some c =>
      [{ subject := "Inertia Switch", verdict := Tri.ofBool (!(switchesOf c .inertiaSwitch).isEmpty),
         detail := s!"{(switchesOf c .inertiaSwitch).length} drawn" }]

def T_9_4_3_c : CheckEntry where
  id := "T.9.4.3.c"
  statement := "every Inertia Switch declares latching true (latches until manually reset); with none this holds"
  decide d := withCircuit d fun c => Tri.all (switchesOf c .inertiaSwitch) fun x => flagIs true x.latching
  explain d := match d.circuit with
    | none => noCircuit
    | some c => (switchesOf c .inertiaSwitch).map fun x =>
        { subject := x.id, verdict := flagIs true x.latching, detail := s!"latching {flagName x.latching}" }

/-! ## Evidence -/

def IC_9_1_2 : CheckEntry := evidenceEntry "IC.9.1.2" "demonstrating the Shutdown Circuit at Technical Inspection: evidence"
def IC_9_1_3 : CheckEntry := evidenceEntry "IC.9.1.3" "the electrical symbol near the PMS and CMS: evidence"
def T_9_4_2 : CheckEntry := evidenceEntry "T.9.4.2"
  "the Inertia Switch is a resettable automotive crash sensor, rigidly attached and removable to test: evidence"
def T_9_4_3_a : CheckEntry := evidenceEntry "T.9.4.3.a" "the Inertia Switch trigger deceleration (8 g to 11 g): evidence"

end Chassis
