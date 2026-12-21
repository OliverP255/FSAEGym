import Chassis.Rules.Ground
import Chassis.Rules.Bodywork
import Chassis.Rules.Layout

/-!
# T.7 Bodywork and Aerodynamic Devices

Parts are axis-aligned boxes. Bodywork is role `bodywork` (conventional bodywork
or a nose cone, T.7.2.1); Aerodynamic Devices are role `aeroDevice` (T.7.1.1,
T.7.2.2). The ground is the plane under the tyres (as V.1.4.1). Tyre faces are
the planes y = centre ± width/2 (as V.1.1).

The location rules come down to: no point of a box's plan rectangle lies in a
region R, an intersection of strict half-planes x ≷ c, y ≷ c. A certificate
(one half-plane misses the box, or two on one axis contradict) shows the box
avoids R; a rational point found among a few candidates shows it does not. A
height limit L applies where R holds: a box's top is the same over its whole
plan, so the box meets the limit when its top is within L or it avoids R.
-/

namespace Chassis

/-! ## Regions -/

/-- A strict half-plane in plan view: x (or y) greater (or less) than c. -/
structure HP where
  onX : Bool
  gt : Bool
  c : Rat
  deriving DecidableEq, Repr

def gtX (c : Rat) : HP := ⟨true, true, c⟩
def ltX (c : Rat) : HP := ⟨true, false, c⟩
def gtY (c : Rat) : HP := ⟨false, true, c⟩
def ltY (c : Rat) : HP := ⟨false, false, c⟩

def HP.holds (h : HP) (x y : Rat) : Bool :=
  if h.gt then decide (h.c < (if h.onX then x else y)) else decide ((if h.onX then x else y) < h.c)

def HP.lo (p : Part) (h : HP) : Rat := if h.onX then p.min.x else p.min.y
def HP.hi (p : Part) (h : HP) : Rat := if h.onX then p.max.x else p.max.y

/-- No point of the box's plan rectangle is in the half-plane. -/
def HP.misses (p : Part) (h : HP) : Bool := if h.gt then decide (h.hi p ≤ h.c) else decide (h.c ≤ h.lo p)

/-- `h` (greater than) and `k` (less than) on one axis leave no room. -/
def HP.clash (h k : HP) : Bool := h.onX == k.onX && h.gt && !k.gt && decide (k.c ≤ h.c)

def emptyCert (p : Part) (R : List HP) : Bool := R.any (·.misses p) || R.any fun h => R.any (h.clash ·)

def mids (l : List Rat) : List Rat := l ++ l.flatMap fun a => l.map fun b => (a + b) / 2

def candX (p : Part) (R : List HP) : List Rat := mids ([p.min.x, p.max.x] ++ (R.filter (·.onX)).map (·.c))
def candY (p : Part) (R : List HP) : List Rat := mids ([p.min.y, p.max.y] ++ (R.filter (!·.onX)).map (·.c))

def inPlan (p : Part) (x y : Rat) : Bool := decide (p.min.x ≤ x ∧ x ≤ p.max.x ∧ p.min.y ≤ y ∧ y ≤ p.max.y)

/-- A point of the box's plan rectangle in R, if one is found. -/
def witness? (p : Part) (R : List HP) : Option (Rat × Rat) :=
  ((candX p R).flatMap fun x => (candY p R).map (x, ·)).find? fun q => inPlan p q.1 q.2 && R.all (·.holds q.1 q.2)

/-- Every point of the box in region R is at most L above the ground `g`. -/
def heightTri (p : Part) (g L : Rat) (R : List HP) : Tri :=
  if p.max.z - g ≤ L then .yes
  else if emptyCert p R then .yes
  else if (witness? p R).isSome && decide (p.min.z ≤ p.max.z) then .no
  else .unknown

/-- No point of the box's plan rectangle is in region R. -/
def avoidTri (p : Part) (R : List HP) : Tri :=
  if emptyCert p R then .yes else if (witness? p R).isSome then .no else .unknown

/-! ## The car's reference planes -/

structure Geo where
  /-- Front and rear axle centre lines (x). -/
  fx : Rat
  rx : Rat
  /-- The most rearward front-tyre front, the most forward rear-tyre rear (x). -/
  fFront : Rat
  rRear : Rat
  /-- Outer and inner tyre faces (y): left front, right front, left rear, right rear. -/
  lfo : Rat
  rfo : Rat
  lfi : Rat
  rfi : Rat
  lro : Rat
  rro : Rat
  lri : Rat
  rri : Rat
  /-- The ground. -/
  g : Rat
  deriving Repr

def wheelAt (d : Design) (pos : WheelPosition) : Option Wheel := d.wheels.find? (·.position == pos)

/-- The four tyres, each axle's two centres at one x, the front axle ahead of the rear, left tyres at
y > 0 and right at y < 0, and one ground plane. -/
def geo? (d : Design) : Option Geo :=
  match wheelAt d .FL, wheelAt d .FR, wheelAt d .RL, wheelAt d .RR, ground? d with
  | some fl, some fr, some rl, some rr, some g =>
    if fl.center.x = fr.center.x ∧ rl.center.x = rr.center.x ∧ rl.center.x < fl.center.x ∧
        0 < fl.center.y ∧ fr.center.y < 0 ∧ 0 < rl.center.y ∧ rr.center.y < 0 then
      some { fx := fl.center.x, rx := rl.center.x,
             fFront := min (fl.center.x + fl.radius) (fr.center.x + fr.radius),
             rRear := max (rl.center.x - rl.radius) (rr.center.x - rr.radius),
             lfo := fl.center.y + fl.width / 2, rfo := fr.center.y - fr.width / 2,
             lfi := fl.center.y - fl.width / 2, rfi := fr.center.y + fr.width / 2,
             lro := rl.center.y + rl.width / 2, rro := rr.center.y - rr.width / 2,
             lri := rl.center.y - rl.width / 2, rri := rr.center.y + rr.width / 2, g }
    else none
  | _, _, _, _, _ => none

/-- The Head Restraint Plane (T.7.3.2): the rear face of the head restraint padding, read as the front
face of its support (the most rearward, if several are drawn). -/
def hrp? (d : Design) : Option Rat :=
  match (d.parts.filter (·.role == .headRestraint)).map (·.min.x) with
  | [] => none
  | x :: xs => some (xs.foldl min x)

def bodyParts (d : Design) : List Part := d.parts.filter (·.role == .bodywork)
def aeroParts (d : Design) : List Part := d.parts.filter (·.role == .aeroDevice)

/-- Outside the Rear Aerodynamic Zone (T.7.3.3): ahead of the Head Restraint Plane, or outboard of a
rear tyre's inner face. -/
def notRAZ (G : Geo) (h : Rat) : List HP := [gtX h, gtY G.lri, ltY G.rri]

/-- T.7.7.1.c's region: ahead of the front axle and outboard of a front tyre's inner face. -/
def regionC (G : Geo) : List (List HP) := [[gtX G.fx, gtY G.lfi], [gtX G.fx, ltY G.rfi]]

/-- T.7.7.1 as (region, limit) pairs: anywhere ≤ 1200 (in the zone), outside the zone ≤ 500, region c ≤ 250. -/
def aeroLimits (G : Geo) (h : Rat) : List (List HP × Rat) :=
  ([], 1200) :: (notRAZ G h).map (fun n => ([n], 500)) ++ (regionC G).map (·, 250)

/-- Outside T.7.7.2's unrestricted zone: behind the rear or ahead of the front axle, or |y| > 400. -/
def outZone (G : Geo) : List HP := [ltX G.rx, gtX G.fx, ltY (-400), gtY 400]

/-- T.7.7.1's limits applied to the bodywork outside T.7.7.2's zone. -/
def bodyLimits (G : Geo) (h : Rat) : List (List HP × Rat) :=
  (outZone G).flatMap (fun o => ([o], 1200) :: (notRAZ G h).map (fun n => ([o, n], 500))) ++
    (regionC G).map (·, 250)

def limitsTri (p : Part) (g : Rat) (ls : List (List HP × Rat)) : Tri := Tri.all ls fun l => heightTri p g l.2 l.1

/-! ## T.7.5, T.7.6, T.7.7.1: Aerodynamic Devices -/

def withGeo (d : Design) (f : Geo → Rat → Tri) : Tri :=
  match geo? d, hrp? d with
  | some G, some h => f G h
  | _, _ => .unknown

def noAero : List Finding :=
  [{ subject := "Aerodynamic Devices", verdict := .yes, detail := "no part is tagged aeroDevice: nothing to check" }]

def aeroDetail (d : Design) (p : Part) : String :=
  if (geo? d).isNone then "needs four tyres (front and rear axles at one x each) and one ground plane"
  else if (hrp? d).isNone then "needs a headRestraint part for the Head Restraint Plane"
  else s!"box x {fmt3 p.min.x}..{fmt3 p.max.x}, y {fmt3 p.min.y}..{fmt3 p.max.y}, top z {fmt3 p.max.z}"

def aeroFindings (d : Design) (t : Part → Tri) : List Finding :=
  if (aeroParts d).isEmpty then noAero
  else (aeroParts d).map fun p => { subject := p.name, verdict := t p, detail := aeroDetail d p }

def lengthTri (G : Geo) (p : Part) : Tri := (avoidTri p [gtX (G.fFront + 700)]).and (avoidTri p [ltX (G.rRear - 250)])

def T_7_5 : CheckEntry where
  id := "T.7.5"
  statement := "in plan view no point of an Aerodynamic Device box is more than 700 mm ahead of the front of the " ++
    "front tyres (the most rearward front-tyre front) or more than 250 mm behind the rear of the rear tyres (the " ++
    "most forward rear-tyre rear); with no Aerodynamic Device this holds"
  decide d := Tri.all (aeroParts d) fun p => withGeo d fun G _ => lengthTri G p
  explain d := aeroFindings d fun p => withGeo d fun G _ => lengthTri G p

/-- Between the axles: on each side, inboard of the line joining the front and rear tyres' outer faces
(tested at both ends of the box's span; the line is straight). -/
def lineL (G : Geo) (x : Rat) : Rat := G.lro + (x - G.rx) * (G.lfo - G.lro) / (G.fx - G.rx)
def lineR (G : Geo) (x : Rat) : Rat := G.rro + (x - G.rx) * (G.rfo - G.rro) / (G.fx - G.rx)

def betweenTri (G : Geo) (p : Part) : Tri :=
  if p.max.x < G.rx ∨ G.fx < p.min.x ∨ p.max.y < p.min.y ∨ p.max.x < p.min.x then .yes
  else if G.fx < G.rx then .unknown else
  let x1 := max p.min.x G.rx
  let x2 := min p.max.x G.fx
  Tri.ofBool (decide (p.max.y ≤ lineL G x1 ∧ p.max.y ≤ lineL G x2 ∧ lineR G x1 ≤ p.min.y ∧ lineR G x2 ≤ p.min.y))

def widthTri (G : Geo) (h : Rat) (p : Part) : Tri :=
  ((avoidTri p [gtX G.fx, gtY G.lfo]).and (avoidTri p [gtX G.fx, ltY G.rfo])).and
    ((betweenTri G p).and
      (((avoidTri p [ltX G.rx, gtY G.lri]).and (avoidTri p [ltX G.rx, ltY G.rri])).and (avoidTri p [ltX G.rx, gtX h])))

def T_7_6 : CheckEntry where
  id := "T.7.6"
  statement := "in plan view every point of an Aerodynamic Device box ahead of the front axle is within the planes " ++
    "of the front tyres' outer faces; between the axles, within the lines joining the front and rear tyres' outer " ++
    "faces (at the wheel centres' x); behind the rear axle, in the Rear Aerodynamic Zone (within the rear tyres' " ++
    "inner faces and behind the Head Restraint Plane, the rear face of the headRestraint padding); with no " ++
    "Aerodynamic Device this holds"
  decide d := Tri.all (aeroParts d) fun p => withGeo d fun G h => widthTri G h p
  explain d := aeroFindings d fun p => withGeo d fun G h => widthTri G h p

def T_7_7_1 : CheckEntry where
  id := "T.7.7.1"
  statement := "every point of an Aerodynamic Device box is at most 1200 mm above the ground; at most 500 mm where " ++
    "it is outside the Rear Aerodynamic Zone (ahead of the Head Restraint Plane or outboard of a rear tyre's inner " ++
    "face); at most 250 mm where it is ahead of the front axle and outboard of a front tyre's inner face; with no " ++
    "Aerodynamic Device this holds"
  decide d := Tri.all (aeroParts d) fun p => withGeo d fun G h => limitsTri p G.g (aeroLimits G h)
  explain d := aeroFindings d fun p => withGeo d fun G h => limitsTri p G.g (aeroLimits G h)

/-! ## T.7.7.2: bodywork outside the unrestricted zone -/

def bodyHeightTri (d : Design) (p : Part) : Tri := withGeo d fun G h => limitsTri p G.g (bodyLimits G h)

def bodyDetail (d : Design) (p : Part) : String :=
  match geo? d, hrp? d with
  | some G, some _ => s!"box x {fmt3 p.min.x}..{fmt3 p.max.x}, y {fmt3 p.min.y}..{fmt3 p.max.y}, top " ++
      s!"{fmt3 (p.max.z - G.g)} mm above the ground; zone x {fmt3 G.rx}..{fmt3 G.fx}, |y| ≤ 400"
  | none, _ => "needs four tyres (front and rear axles at one x each) and one ground plane"
  | _, none => "needs a headRestraint part for the Head Restraint Plane"

def T_7_7_2 : CheckEntry where
  id := "T.7.7.2"
  statement := "bodywork height is unrestricted between the axle planes and within 400 mm of the centreline; read " ++
    "as a permission, so every point of a bodywork box outside that zone meets T.7.7.1's limits for where it is: " ++
    "at most 1200 mm above the ground, 500 mm outside the Rear Aerodynamic Zone, 250 mm ahead of the front axle " ++
    "and outboard of a front tyre's inner face"
  decide d := Tri.all (bodyParts d) (bodyHeightTri d)
  explain d := if (bodyParts d).isEmpty then
      [({ subject := "bodywork", verdict := .yes, detail := "no part is tagged bodywork" } : Finding)]
    else (bodyParts d).map fun p => { subject := p.name, verdict := bodyHeightTri d p, detail := bodyDetail d p }

/-! ## T.7.4: bodywork and Aerodynamic Devices meet V.1.1 and V.1.4.1 -/

def partBox (p : Part) : Box := ⟨p.name, p.min, p.max⟩
def partObs1 (p : Part) : Obs := .box p.name (floorV p.min) (ceilV p.max)

def v11Box (d : Design) (p : Part) : Bool :=
  d.wheels.all fun w => !overTyre (partBox p) w && !(outboardOf (partBox p) w && sideOverlap (partBox p) w) &&
    !enters (partBox p) (tyreZone w)

def groundBox (d : Design) (p : Part) : Tri :=
  match ground? d, travelCorners? d with
  | some g, some cs => if obsAbove cs g (partObs1 p) then .yes else .unknown
  | _, _ => .unknown

def locTri (d : Design) (p : Part) : Tri := (Tri.ofBool (v11Box d p)).and (groundBox d p)

def T_7_4 : CheckEntry where
  id := "T.7.4"
  statement := "every bodywork and Aerodynamic Device box meets V.1.1 (a, b and c, as read there) and V.1.4.1 " ++
    "(as read there, pass-only, A-RIGID-BODY-TRAVEL)"
  decide d := if d.wheels.isEmpty then .unknown else Tri.all (bodyParts d ++ aeroParts d) (locTri d)
  explain d := (bodyParts d ++ aeroParts d).map fun p =>
    { subject := p.name, verdict := locTri d p,
      detail := (if v11Box d p then "clear of the tyres (V.1.1)" else "meets a tyre's V.1.1 region") ++ "; " ++
        (if groundBox d p == .yes then "above the ground over the travel (V.1.4.1)"
         else "not shown above the ground over the travel (V.1.4.1)") }

/-! ## T.7.2.4 forward facing edge radii -/

/-- Another bodywork box wholly ahead of `p` covers its front-view rectangle. -/
def shielded (d : Design) (p : Part) : Bool :=
  (bodyParts d).any fun o => o != p && decide (p.max.x ≤ o.min.x ∧ o.min.y ≤ p.min.y ∧ p.max.y ≤ o.max.y ∧
    o.min.z ≤ p.min.z ∧ p.max.z ≤ o.max.z)

def edgeParts (d : Design) : List Part := (bodyParts d).filter (!shielded d ·)

def edgeTri (p : Part) : Tri :=
  match p.forwardEdgeRadiusMm with
  | some r => Tri.ofBool (decide (38 ≤ r))
  | none => .unknown

def edgeDetail (p : Part) : String :=
  match p.forwardEdgeRadiusMm with
  | some r => s!"forwardEdgeRadiusMm {fmt3 r} (at least 38)"
  | none => "no forwardEdgeRadiusMm declared"

def edgeFinding (d : Design) (p : Part) : Finding :=
  if shielded d p then { subject := p.name, verdict := .yes, detail := "shielded by bodywork ahead of it" }
  else { subject := p.name, verdict := edgeTri p, detail := edgeDetail p,
         value := p.forwardEdgeRadiusMm.map ratF, bound := some (.atLeast 38), unit := "mm" }

def T_7_2_4 : CheckEntry where
  id := "T.7.2.4"
  statement := "every bodywork box not shielded (by another bodywork box wholly ahead of it covering its front-view " ++
    "rectangle) declares forwardEdgeRadiusMm of at least 38 mm; that the radius extends 45° along the top, sides " ++
    "and bottom, and is built, needs evidence"
  decide d := if (bodyParts d).isEmpty then .unknown else Tri.all (edgeParts d) edgeTri
  explain d := (bodyParts d).map (edgeFinding d)

/-! ## Aerodynamic Device edges, and evidence rows -/

def noAeroTri (d : Design) : Tri := if (aeroParts d).isEmpty then .yes else .unknown

def T_7_1_4 : CheckEntry where
  id := "T.7.1.4"
  statement := "no part is tagged aeroDevice, so there are no Aerodynamic Device edges (with one, the edge radii are " ++
    "not in the format: undetermined)"
  decide := noAeroTri
  explain d := if (aeroParts d).isEmpty then noAero
    else [{ subject := "Aerodynamic Devices", verdict := .unknown, detail := "edge radii are not in the format" }]

def T_7_1_5 : CheckEntry where
  id := "T.7.1.5"
  statement := "no part is tagged aeroDevice, so there are no Aerodynamic Device edges (with one, edge sharpness is " ++
    "not in the format: undetermined)"
  decide := noAeroTri
  explain d := if (aeroParts d).isEmpty then noAero
    else [{ subject := "Aerodynamic Devices", verdict := .unknown, detail := "edge sharpness is not in the format" }]

def evidenceEntry (id stmt : String) : CheckEntry where
  id := id
  statement := stmt
  decide _ := .unknown
  explain _ := [{ subject := id, verdict := .unknown, detail := stmt }]

def T_7_1_2 : CheckEntry := evidenceEntry "T.7.1.2" "no powered device moves air from under the vehicle: evidence"
def T_7_1_3 : CheckEntry := evidenceEntry "T.7.1.3" "Aerodynamic Device mountings are rigid and do not oscillate: evidence"
def T_7_2_3 : CheckEntry := evidenceEntry "T.7.2.3"
  "no openings into the cockpit from the front back to the Main Hoop or Firewall, other than the cockpit opening and minimal openings around the front suspension: boxes cannot represent openings, evidence"

end Chassis
