import Std.Data.HashMap
import Fsae.Report
import Fsae.Rules.IdentificationSystems
import Fsae.Rules.Hollow

/-!
# Real parts (`--parts`): checking the parts themselves instead of their layout boxes

A layout box is an envelope. `parts.json` describes the placed solid of a part from both sides:

* `extent`: its bounding box; `cover`: boxes whose union contains it (outer bounds);
* `points`: points on it; `filled`: boxes wholly inside it (inner bounds).

A rule that keeps parts out of a region is decided by the outer bounds, and broken by the points. A rule that needs material somewhere
is decided by the filled boxes, and broken by the cover. A rule about a part's size reads its extent. Each rule's own check is run
on a design whose boxes are replaced by those bounds (`reshape`), so its proof still applies; `FsaeProofs/RealParts.lean` proves
that the verdict carries over to every set of boxes between the bounds.

A part that moves (`moves`) keeps its layout box, which is the envelope of the movement, enlarged to hold the solid.
-/

namespace Fsae

inductive PartSource where
  | makerCad | communityCad | teamCad | simplified
  deriving DecidableEq, Repr, Inhabited

inductive PartMatch where
  | exact | standIn | simplified
  deriving DecidableEq, Repr, Inhabited

/-- A hole in a firewall or floor panel, closed round the part that passes through it. -/
structure Sealed where
  /-- The part in the hole: its name in `parts.json`. -/
  filler : String
  box : Box

/-- How a part with an end on the car and an end at a wheel moves (A-LINK-MOTION). -/
structure Moves where
  /-- Its pivot on the car, or two points on the axis it swings about. -/
  body : List Vec3
  /-- Its end at the wheel. -/
  wheel : Vec3
  /-- That end turns with the wheel. -/
  steers : Bool
  /-- A tie rod: the pivot moves along y with the rack. -/
  rack : Bool := false

/-- What the layout calls the part, or what it is fixed to when the layout has no box for it. -/
structure RealPart where
  name : String
  /-- Moves with this wheel. -/
  wheel : Option WheelPosition := none
  /-- Fixed to the car, at one end at least. -/
  body : Bool := false
  /-- With `wheel`: part of the rim, which turns on the axle. -/
  rim : Bool := false
  moves : Option Moves := none
  /-- This is the tyre itself, or the rim: the wheel, as the rules read it from the layout. -/
  tyre : Option WheelPosition := none
  /-- Given as the steering wheel. -/
  steering : Bool := false
  /-- Given as the steering wheel, and where `design.json` has it. -/
  steeringAt : Bool := false
  /-- This is a frame tube, as `design.json` has it. -/
  tube : Bool := false
  role : PartRole := .other
  material : Option PartMaterial := none
  geometry : PartSource
  fit : PartMatch
  tol : Rat
  extent : Box
  /-- Already cut to the extent. -/
  cover : List Box
  points : List Vec3
  filled : List Box := []
  /-- Holes given as closed, and whether the part named is shown to fill each. -/
  sealedHoles : List (Sealed × Bool) := []

/-- No layout box: a part at a wheel or on the car's body. -/
def RealPart.extra (r : RealPart) : Bool := r.wheel.isSome || r.body

/-! ## Replacing the boxes -/

/-! ## Joining boxes -/

/-- `b` starts in `a` along the axis and has the same faces on the other two: together they are one box. -/
def join2 (k : Coord) (a b : Box) : Option Box :=
  if (Coord.all.all fun j => decide (j = k) || decide (a.lo.on j = b.lo.on j ∧ a.hi.on j = b.hi.on j)) &&
      decide (a.lo.on k ≤ b.lo.on k ∧ b.lo.on k ≤ a.hi.on k) then
    some { a with hi := a.hi.put k (max (a.hi.on k) (b.hi.on k)) }
  else none

def joinRun (k : Coord) : List Box → List Box
  | [] => []
  | [a] => [a]
  | a :: b :: rest => match join2 k a b with
    | some c => joinRun k (c :: rest)
    | none => a :: joinRun k (b :: rest)
termination_by bs => bs.length

def lexLe : List Rat → List Rat → Bool
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && lexLe as bs)
  | _, _ => true

/-- Boxes that can be joined along the axis come next to each other. -/
def joinAlong (bs : List Box) (k : Coord) : List Box :=
  let key (b : Box) := ((Coord.all.filter (· ≠ k)).flatMap fun j => [b.lo.on j, b.hi.on j]) ++ [b.lo.on k]
  joinRun k (((bs.map fun b => (key b, b)).mergeSort fun p q => lexLe p.1 q.1).map (·.2))

def joinOrders : List (List Coord) := [[.x, .y, .z], [.x, .z, .y], [.y, .x, .z], [.y, .z, .x], [.z, .x, .y], [.z, .y, .x]]

/-- The same space in fewer boxes: the order of the axes that leaves the fewest. -/
def joinBoxes (bs : List Box) : List Box :=
  joinOrders.foldl (fun best o => let c := (o ++ o).foldl joinAlong bs; if c.length < best.length then c else best) bs

/-! ## Closed holes -/

/-- The free space a seal may close on each side of the part (mm), and the widest hole it may close. -/
def sealMargin : Rat := 10
def sealMax : Rat := 100

/-- The hole's thinnest direction, through the panel. -/
def thinAxis (b : Box) : Coord :=
  let size (k : Coord) := b.hi.on k - b.lo.on k
  if size .x ≤ size .y ∧ size .x ≤ size .z then .x else if size .y ≤ size .z then .y else .z

/-- The part goes right through the hole, and the hole is no wider than allowed round it. -/
def sealGood (R : List RealPart) (s : Sealed) : Bool :=
  match R.find? (·.name == s.filler) with
  | none => false
  | some q =>
    let b := s.box
    let ps := q.cover.filter fun c => Coord.all.all fun k => decide (c.lo.on k ≤ b.hi.on k ∧ b.lo.on k ≤ c.hi.on k)
    let lo (k : Coord) := max (b.lo.on k) (leastOf (ps.map (·.lo.on k)))
    let hi (k : Coord) := min (b.hi.on k) (greatestOf (ps.map (·.hi.on k)))
    !ps.isEmpty && Coord.all.all fun k =>
      if k = thinAxis b then decide (lo k ≤ b.lo.on k ∧ b.hi.on k ≤ hi k)
      else decide (lo k - sealMargin ≤ b.lo.on k ∧ b.hi.on k ≤ hi k + sealMargin ∧ b.hi.on k - b.lo.on k ≤ sealMax)

/-- A closed hole is solid, for a pass, if the part is shown to fill it; for a fail it may be solid in any case, and a line through it is a
line through the panel. -/
def closeHoles (R : List RealPart) : List RealPart :=
  R.map fun r => if r.sealedHoles.isEmpty then r else
    let hs := r.sealedHoles.map fun h => (h.1, sealGood R h.1)
    { r with sealedHoles := hs, cover := joinBoxes (r.cover ++ hs.map (·.1.box)), filled := joinBoxes (r.filled ++ (hs.filter (·.2)).map (·.1.box)) }

/-! ## Largest boxes

A panel given in pieces has edges between them that nothing passes. Boxes that run across them leave fewer to try. -/

/-- The union of the boxes covers `c`. -/
def fillsBox (bs : List Box) (c : Box) : Bool :=
  (minusAll (bs.filter fun b => Coord.all.all fun k => decide (b.lo.on k ≤ c.hi.on k ∧ c.lo.on k ≤ b.hi.on k)) [c]).isEmpty

/-- The box as far along the axis as the union still covers it. -/
def growAlong (bs : List Box) (b : Box) (k : Coord) : Box :=
  let go (b : Box) (cs : List Rat) (slab : Box → Rat → Box) (put : Box → Rat → Box) : Box :=
    (cs.foldl (fun (m : Box × Bool) c => if m.2 && fillsBox bs (slab m.1 c) then (put m.1 c, true) else (m.1, false)) (b, true)).1
  let ups := ((bs.map (·.hi.on k)).filter fun c => decide (b.hi.on k < c)).eraseDups.mergeSort fun x y => decide (x ≤ y)
  let downs := ((bs.map (·.lo.on k)).filter fun c => decide (c < b.lo.on k)).eraseDups.mergeSort fun x y => decide (y ≤ x)
  let b := go b ups (fun b c => { b with lo := b.lo.put k (b.hi.on k), hi := b.hi.put k c }) fun b c => { b with hi := b.hi.put k c }
  go b downs (fun b c => { b with hi := b.hi.put k (b.lo.on k), lo := b.lo.put k c }) fun b c => { b with lo := b.lo.put k c }

/-- Leave out each box that the others cover. -/
def dropCovered : List Box → List Box → List Box
  | kept, [] => kept
  | kept, b :: rest => if fillsBox (kept ++ rest) b then dropCovered kept rest else dropCovered (b :: kept) rest

def spaceOf (b : Box) : Rat := (b.hi.x - b.lo.x) * (b.hi.y - b.lo.y) * (b.hi.z - b.lo.z)

/-- The same space in large boxes, which may overlap. -/
def growBoxes (bs : List Box) : List Box :=
  if bs.length ≤ 1 || 200 < bs.length then bs else
  let big := (bs.flatMap fun b => [[Coord.x, .y, .z], [.z, .y, .x]].map fun o => o.foldl (growAlong bs) b).filter (fillsBox bs)
  dropCovered [] ((big ++ bs).mergeSort fun a b => decide (spaceOf a ≤ spaceOf b))

def growPanel (r : RealPart) : RealPart := { r with cover := growBoxes r.cover, filled := growBoxes r.filled }

def Part.withBox (p : Part) (b : Box) : Part := { p with min := b.lo, max := b.hi }

/-- The smallest box holding both. -/
def hullBox (p : Part) (b : Box) : Box :=
  ⟨p.name, ⟨min p.min.x b.lo.x, min p.min.y b.lo.y, min p.min.z b.lo.z⟩, ⟨max p.max.x b.hi.x, max p.max.y b.hi.y, max p.max.z b.hi.z⟩⟩

def pointBox (n : String) (v : Vec3) : Box := ⟨n, v, v⟩

/-- The layout box is the envelope of a movement, not of one position. -/
def moves (p : Part) : Bool := p.coversFullTravel || [PartRole.pedalBox, .control, .steeringRack].contains p.role

/-- How a rule reads the parts of one role. -/
inductive Use where
  /-- Nothing of the part may be somewhere. -/
  | clear
  /-- Material must be somewhere. -/
  | solid
  /-- Its overall size and position. -/
  | extent
  /-- The space the layout gives it. -/
  | space
  /-- The lowest top of any of its boxes, filled or cover: an upturned edge must not raise it. -/
  | tops
  deriving DecidableEq, Repr, Inhabited

/-- The parts to read finely, by name; `none` is every part. -/
abbrev Pick := Option (List String)
def picked (k : Pick) (n : String) : Bool := match k with | none => true | some ns => ns.contains n

/-- Which bound a design is made of. -/
inductive Side2 where
  /-- For a pass: every part by its extent. -/
  | pass
  /-- For a pass: these parts by their cover boxes. -/
  | passFine (k : Pick)
  /-- For a fail: these parts by all their points, the others by one. -/
  | fail (k : Pick)

def boxesFor (s : Side2) (u : Use) (p : Part) (r : RealPart) : List Box :=
  if moves p then [hullBox p r.extent] else
  match u, s with
  | .space, _ => [hullBox p r.extent]
  | .extent, _ => [r.extent]
  | .tops, _ => r.filled ++ r.cover
  | .clear, .pass => [r.extent]
  | .clear, .passFine k => if picked k r.name then r.cover else [r.extent]
  | .clear, .fail k => (if picked k r.name then r.points else r.points.take 1).map (pointBox r.name)
  | .solid, .fail _ => r.cover
  | .solid, _ => r.filled

abbrev Uses := List (PartRole × Use)
def useOf (us : Uses) (r : PartRole) : Use := (us.lookup r).getD .clear

/-- The real part of a layout box; a jacking point box marks a frame tube. -/
def realOf (R : List RealPart) (p : Part) : Option RealPart :=
  if p.role = .jackingPoint then none else R.find? fun r => r.name = p.name && !r.extra && r.tyre.isNone

def RealPart.asPart (r : RealPart) : Part :=
  { name := r.name, role := r.role, min := r.extent.lo, max := r.extent.hi, material := r.material }

def reshapePart (R : List RealPart) (us : Uses) (s : Side2) (p : Part) : List Part :=
  match realOf R p with
  | none => [p]
  | some r => (boxesFor s (useOf us p.role) p r).map p.withBox

/-- The design with each box replaced by its real part's, and the parts `ex` that have no box added. -/
def reshape (R ex : List RealPart) (us : Uses) (s : Side2) (d : Design) : Design :=
  { d with parts := d.parts.flatMap (reshapePart R us s) ++ ex.flatMap fun r => (boxesFor s (useOf us r.role) r.asPart r).map r.asPart.withBox }

/-! ## How each rule reads parts -/

def liquids : Uses := liquidRoles.map (·, .extent)

/-- Rules whose own check runs on the reshaped design. Roles not named are read as `clear`. -/
def partReadings : List (String × Uses) := [
  ("V.1.1.a", []), ("V.1.1.b", []), ("V.1.1.c", []), ("V.1.4.1", []), ("V.1.4.3", []), ("V.3.2.4.a", []),
  ("F.8.5.6.a", [(.impactAttenuator, .extent)]),
  ("F.8.5.7.a", [(.impactAttenuator, .extent), (.antiIntrusionPlate, .extent)]), ("F.8.5.7.b", [(.impactAttenuator, .extent)]),
  ("F.8.5.3.b", [(.impactAttenuator, .extent)]),
  ("F.8.6.1", [(.antiIntrusionPlate, .extent)]), ("F.8.7.1", [(.antiIntrusionPlate, .extent)]),
  ("F.8.6.3.a", [(.antiIntrusionPlate, .extent)]), ("F.8.6.3.b", []), ("F.8.6.3.c", []),
  ("F.9.1.1.a", []), ("F.9.1.1.b", []), ("F.9.1.2", []), ("F.9.2", []),
  ("T.1.1", []), ("T.1.2", []), ("T.1.4.4", []), ("T.1.5.1", [(.seat, .extent)]), ("T.1.6.3", []),
  ("T.1.7.2", [(.floorCloseout, .solid), (.firewall, .extent), (.seat, .extent), (.antiIntrusionPlate, .extent)]),
  ("T.1.8", [(.firewall, .solid), (.seat, .space), (.floorCloseout, .tops)]),
  ("T.1.8.1.a", [(.firewall, .extent), (.seat, .extent), (.floorCloseout, .solid)]),
  ("T.1.8.2", [(.firewall, .solid), (.floorCloseout, .solid), (.steeringColumn, .extent)]),
  ("T.2.8.3", []), ("T.2.8.4", []), ("T.2.8.5", [(.headRestraint, .extent)]), ("T.3.1.9", []),
  ("T.5.2.2.d", [(.chainGuard, .extent)]), ("T.5.2.7.c", [(.chainGuard, .extent)]),
  ("T.5.5.4", (.seat, .extent) :: liquids), ("T.5.6.1", liquids), ("T.5.6.2.b", [(.firewall, .extent)]),
  ("T.5.6.3", liquids), ("T.5.6.4", liquids), ("T.5.6.5", liquids),
  ("T.7.4", []), ("T.7.5", [(.headRestraint, .extent)]), ("T.7.6", [(.headRestraint, .extent)]),
  ("T.7.7.1", [(.headRestraint, .extent)]), ("T.7.7.2", [(.headRestraint, .extent)]),
  ("T.9.2.1", []), ("IC.1.2", []), ("IC.2.2", []),
  ("IC.5.4.2.a", [(.fuelSystem, .extent)]), ("IC.5.4.3", [(.fuelSystem, .extent)]), ("IC.5.6.3", [(.bodywork, .extent)]),
  ("IC.7.1.1", []), ("IC.7.2.3", []), ("VE.2.1.2.f", []), ("VE.2.1.2.g", [])]

/-! ## Parts at a wheel -/

/-- Rules in which a part at a wheel is read against its own wheel by `wheelReading`. -/
def ownWheelRules : List String := ["V.1.1.a", "V.1.1.c", "V.1.4.1", "V.1.4.3", "V.3.2.4.a"]

/-- "No part of the vehicle": these read the frame tubes too. Every other rule about the frame reads it from `design.json`. -/
def openWheelRules : List String := ["V.1.1.a", "V.1.1.b", "V.1.1.c"]

/-- The parts without a box that the rule's own check reads. A part that only moves with a wheel keeps its height above the ground
(V.1.4.1) and turns with a steered wheel (V.3.2.4.a); one that also has an end on the car is read by `linkFinding` there. -/
def extrasFor (id : String) (R : List RealPart) : List RealPart :=
  let ex := (R.filter (·.extra)).filter fun r =>
    !(r.tube && !openWheelRules.contains id) && !(r.steeringAt && (id == "T.1.1" || id == "T.1.2"))
  if id = "V.1.1.a" || id = "V.1.1.c" then ex.filter (·.wheel.isNone)
  else if id = "V.1.4.1" then ex.filter (·.body)
  else if id = "V.1.4.3" then ex.filter fun r => r.body && r.wheel.isNone
  else if id = "V.3.2.4.a" then ex.filter fun r => r.wheel != some .FL && r.wheel != some .FR
  else ex

/-- In side view the whole box is within the tyre's outer diameter. -/
def inTyreDisc (w : Wheel) (b : Box) : Bool :=
  [b.lo.x, b.hi.x].all fun x => [b.lo.z, b.hi.z].all fun z => decide ((x - w.center.x) ^ 2 + (z - w.center.z) ^ 2 ≤ w.radius ^ 2)

/-- A box of a part at wheel `own` is clear of `w` for the region `meets`: outside it, or at its own wheel and within the tyre's outer
diameter there. -/
def wheelClear (region : Box → Wheel → Bool) (own : WheelPosition) (w : Wheel) (b : Box) : Bool :=
  !region b w || (w.position == own && inTyreDisc w b)

def regionTri (region : Box → Wheel → Bool) (d : Design) (r : RealPart) (own : WheelPosition) : Tri :=
  if d.wheels.all fun w => r.cover.all (wheelClear region own w) then .yes
  else if d.wheels.any fun w => r.points.any fun v => !wheelClear region own w (pointBox r.name v) then .no
  else .unknown

def wheelGroundTri (d : Design) (r : RealPart) : Tri :=
  match ground? d with
  | some g => Tri.ofBool (decide (g < r.extent.lo.z))
  | none => .unknown

/-- V.1.4.3 for a part at a wheel. The wheel's comes down as its tyre flattens. One with an end on the car too is passed only if it would
also clear the ground moving with the body, and is failed only where it is. -/
def wheelContactTri (d : Design) (r : RealPart) : Tri :=
  match ground? d with
  | none => .unknown
  | some g =>
    if r.extent.lo.z ≤ g then .no else
    match travelCorners? d, allowance? (groundOf d).tyreFlattenMm, allowance? (groundOf d).flexMm with
    | some cs, some t, some f =>
      if g + f < r.extent.lo.z - t ∧ (r.body → obsAbove (withTyre t cs) (g + f) (.box r.name r.extent.lo r.extent.hi)) then .yes
      else if !r.body ∧ r.extent.lo.z - t ≤ g then .no else .unknown
    | _, _, _ => .unknown

def wheelTri (id : String) (d : Design) (r : RealPart) (own : WheelPosition) : Tri :=
  if d.wheels.isEmpty then .unknown
  else if id = "V.1.1.a" then regionTri overTyre d r own
  else if id = "V.1.1.c" then regionTri (fun b w => enters b (tyreZone w)) d r own
  else if id = "V.1.4.3" then wheelContactTri d r
  else wheelGroundTri d r

def wheelFinding (id : String) (d : Design) (r : RealPart) (own : WheelPosition) : Finding :=
  let v := wheelTri id d r own
  { subject := r.name, verdict := v, detail :=
      if id = "V.1.4.1" || id = "V.1.4.3" then s!"moves with wheel {own.toString}; lowest point z {fmt3 r.extent.lo.z}"
      else s!"at wheel {own.toString}: " ++ match v with
        | .yes => "within the tyre's outer diameter wherever it is between the wheel's planes, and clear of the other tyres"
        | .no => "a point of it is in a tyre's zone, outside its own tyre's outer diameter"
        | .unknown => "a cover box reaches into a tyre's zone, but no point of the part is shown there" }

/-! ### V.3.2.4.a: parts with one end on the car and one at a front wheel -/

/-- The rim's parts must reach this near the axle, and this near the depth of the tyre's inner side: a rim with a part left out would seem
hollower than it is. -/
def rimAxle : Rat := 75
def rimEdge : Rat := 25

def rimOf (R : List RealPart) (own : WheelPosition) : List Box := (R.filter fun r => r.rim && r.wheel == some own).flatMap (·.cover)
def tyreOf (R : List RealPart) (own : WheelPosition) : List Box := (R.filter (·.tyre == some own)).flatMap (·.cover)

/-- Why the wheel's hollow cannot be read, or none. -/
def rimMissing (sc : SteerCorner) (rim tyre : List Box) : Option String :=
  let s := outSide sc.c
  if rim.isEmpty then some "no part of its rim is given (rim: true)"
  else if tyre.isEmpty then some "its tyre is not given"
  else if !rim.any fun b => decide (axleGap2 sc.c b ≤ rimAxle ^ 2) then
    some s!"no box of its rim comes within {fmt3 rimAxle} mm of the axle, so the wheel centre is missing"
  else if !rim.any fun b => tyre.all fun t => decide (innerY s b ≤ innerY s t + rimEdge) then
    some s!"no box of its rim comes within {fmt3 rimEdge} mm of the depth of the tyre's inner side, so the inner half is missing"
  else none

def motionOf (sc : SteerCorner) (r : RealPart) : Option LinkMotion :=
  r.moves.bind fun v => linkMotion v.body v.wheel (if v.steers then v.wheel else sc.o) v.rack

/-- The part's cover boxes, where they are, are clear of the solid cylinder of a front wheel. -/
def clearOfSolid (sc : SteerCorner) (r : RealPart) : Bool :=
  stepsClear sc (r.cover.map fun b => Obs.box r.name b.lo b.hi) (steerUs sc)

/-- A front wheel as V.3.2.4.a reads the links there. Worked out once for all of them. -/
structure RimAt where
  own : WheelPosition
  sc : SteerCorner
  /-- Why the hollow cannot be read, or none. -/
  missing : Option String
  zs : List Hollow

def rimAt (R : List RealPart) (d : Design) (w : Wheel) : Option RimAt := (steerCorner? d w).map fun sc =>
  let rim := rimOf R w.position
  let tyre := tyreOf R w.position
  { own := w.position, sc, missing := rimMissing sc rim tyre, zs := hollows sc (rim ++ tyre) }

def rimsAt (R : List RealPart) (d : Design) : List (Option RimAt) := (d.wheels.filter isFront).map (rimAt R d)

/-- The part is clear of the rim and tyre at its own wheel: as it moves, its cover is in the wheel's hollow or inboard of the wheel. -/
def linkOwnClear (c : RimAt) (r : RealPart) : Bool :=
  c.missing.isNone && match motionOf c.sc r with
    | some m => linkClearIn c.sc c.zs m r.cover
    | none => false

def linkTriOf (cs : List (Option RimAt)) (r : RealPart) (own : WheelPosition) : Tri :=
  if !cs.isEmpty && cs.all fun
    | none => false
    | some c => if c.own == own then linkOwnClear c r else clearOfSolid c.sc r
  then .yes else .unknown

def linkTri (R : List RealPart) (d : Design) (r : RealPart) (own : WheelPosition) : Tri := linkTriOf (rimsAt R d) r own

/-- `cs` is `rimsAt R d`. -/
def linkFinding (cs : List (Option RimAt)) (r : RealPart) (own : WheelPosition) : Finding :=
  let v := linkTriOf cs r own
  { subject := r.name, verdict := v, detail :=
      (match r.moves with
        | none => s!"with one end on the car and one at wheel {own.toString}: "
        | some m => s!"moves with wheel {own.toString} at {vecStr m.wheel}{if m.steers then ", which steers" else ""}, and with the " ++
            s!"{if m.rack then "rack" else "car"} at {" and ".intercalate (m.body.map vecStr)}: ") ++
      match v, (cs.filterMap id).find? (·.own == own) with
      | .yes, _ => "clear of the rim and tyre at every steer angle and height"
      | _, none => "that wheel has no steering data"
      | _, some c =>
        match c.missing, motionOf c.sc r with
        | some why, _ => why
        | _, none => "needs moves, which says how it moves with the wheel"
        | none, some m =>
          match linkBlocked c.sc c.zs m r.cover with
          | [] => "not shown clear of the other front wheel"
          | b :: bs => s!"{bs.length + 1} of {r.cover.length} cover boxes not shown clear of the rim and tyre, such as the one from " ++
              s!"{vecStr b.lo} to {vecStr b.hi}; the wheel is hollow to " ++ ", ".intercalate (c.zs.filterMap fun z =>
                z.r2.map fun r2 => s!"{fmt3 (sqrtDown r2)} mm from the axle up to y {fmt3 (outSide c.sc.c * z.Y)}") }

/-- The parts at a wheel, for the rules in `ownWheelRules`. -/
def wheelReading (id : String) (R : List RealPart) (d : Design) : List Finding :=
  if id = "V.3.2.4.a" then
    let cs := rimsAt R d
    R.filterMap fun r => match r.wheel with
      | some own => if r.body && (own == .FL || own == .FR) then some (linkFinding cs r own) else none
      | none => none
  else if ownWheelRules.contains id then R.filterMap fun r => r.wheel.map (wheelFinding id d r) else []

/-! ## Rules that need more than one bound at once -/

/-- The part's box or, with a real part, its extent. -/
def extentPart (R : List RealPart) (p : Part) : Part :=
  match realOf R p with
  | some r => p.withBox r.extent
  | none => p

def filledParts (R : List RealPart) (p : Part) : List Part :=
  match realOf R p with
  | some r => r.filled.map p.withBox
  | none => [p]

def coverParts (R : List RealPart) (p : Part) : List Part :=
  match realOf R p with
  | some r => r.cover.map p.withBox
  | none => [p]

/-- Every box read by its extent. -/
def extentDesign (R : List RealPart) (d : Design) : Design := { d with parts := d.parts.map (extentPart R) }

/-- `t`, but a yes only with `more`. -/
def yesOnlyIf (t : Tri) (more : Bool) : Tri := if t == .yes && !more then .unknown else t

/-- F.8.2.1: the filled boxes that are as thick as the plate's extent make up at least 90% of its volume, so it is a flat plate of that
thickness. -/
def flatPlate (R : List RealPart) (p : Part) : Bool :=
  let e := extentPart R p
  let fs := (filledParts R p).filter fun f => decide (e.thickness - onTol ≤ f.thickness)
  (listPairs fs).all (fun q => !overlapIn q.1 q.2) && decide (9 / 10 * boxVolume e ≤ (fs.map boxVolume).sum)

def plateParts (R : List RealPart) (d : Design) : Tri :=
  yesOnlyIf (F_8_2_1.decide (extentDesign R d)) (((d.part? .antiIntrusionPlate).map (flatPlate R)).getD false)

/-- F.8.2.2.a: each end of the bulkhead tubes' centrelines is in a filled box. -/
def nodesFilled (R : List RealPart) (d : Design) : Bool :=
  (partsWith d .antiIntrusionPlate).any fun p => (bulkheadNodes d).all fun i => (filledParts R p).any fun f =>
    decide (f.min.y - onTol ≤ (d.pos i).y ∧ (d.pos i).y ≤ f.max.y + onTol ∧ f.min.z - onTol ≤ (d.pos i).z ∧ (d.pos i).z ≤ f.max.z + onTol)

def outlineParts (R : List RealPart) (d : Design) : Tri := yesOnlyIf (L_F_8_2_2_a.decide (extentDesign R d)) (nodesFilled R d)

/-- T.2.8: for every head restraint one filled box meets the dimensions by itself. -/
def restraintParts (R : List RealPart) (d : Design) : Tri :=
  yesOnlyIf (T_2_8.decide (extentDesign R d)) ((partsWith d .headRestraint).all fun p =>
    (filledParts R p).any fun f => T_2_8.decide { d with parts := [f] } == .yes)

/-- T.7.2.4: no edge is excused as shielded, since a box ahead of it may be larger than the bodywork in it. -/
def edgePartsTri (R : List RealPart) (d : Design) : Tri :=
  if (bodyParts d).isEmpty then .unknown
  else if Tri.all (bodyParts d) edgeTri == .yes then .yes
  else if T_7_2_4.decide (extentDesign R d) == .no then .no else .unknown

/-- T.1.7.4: near another panel by their filled boxes; not near any by their covers. -/
def gapPartsTri (R : List RealPart) (d : Design) : Tri :=
  let fs := floors d
  let near (f : Part → List Part) (p q : Part) : Bool := (f p).any fun a => (f q).any fun b => decide (boxGap2 a b ≤ 9)
  if fs.isEmpty then .unknown else if fs.length ≤ 1 then .yes
  else if fs.all fun p => fs.any fun q => decide (q ≠ p) && near (filledParts R) p q then .yes
  else if fs.any fun p => fs.all fun q => decide (q = p) || !near (coverParts R) p q then .no
  else .unknown

/-- T.1.8.6.a: each firewall also has filled boxes that meet, at its bottom edge, filled boxes of another panel. -/
def bottomParts (R : List RealPart) (d : Design) : Tri :=
  let ps := floors d ++ partsWith d .firewall
  yesOnlyIf (T_1_8_6_a.decide (extentDesign R d)) ((partsWith d .firewall).all fun w => (filledParts R w).any fun a =>
    decide (a.min.z ≤ (extentPart R w).min.z + 1) && ps.any fun q => decide (q ≠ w) && (filledParts R q).any (bottomMeets a))

/-- T.1.8.6.d for one line and one panel. -/
def passPartsTri (R : List RealPart) (w : Part) (l : SystemLine) : Tri :=
  let e := extentPart R w
  let t := Tri.all l.runs (if w.role == .floorCloseout then floorPassTri e l else passTri e l)
  match t, realOf R w with
  | .yes, _ => .yes
  | t, none => t
  | t, some r =>
    if r.cover.all fun c => Tri.all l.runs (fun ab => runClearTri 0 c l.r 6 ab.1 ab.2) == .yes then .yes
    else if t == .no && r.points.any fun v => l.runs.any fun ab => decide (dist2 v (lerp ab.1 ab.2 (projT ab.1 ab.2 v)) < l.r ^ 2) then .no
    else .unknown

def panels (d : Design) : List Part := partsWith d .firewall ++ partsWith d .floorCloseout

def grommetPartsTri (R : List RealPart) (d : Design) : Tri :=
  if (partsWith d .firewall).isEmpty then .unknown
  else onLines (carLines d) fun l => Tri.all (panels d) fun w => passPartsTri R w l

/-- The x values at which the set of boxes over a station changes, between `lo` and `hi`, and one x between each two. -/
def stations (bs : List Part) (lo hi : Rat) : List Rat :=
  let inner := (bs.flatMap fun b => [b.min.x, b.max.x]).filter fun x => decide (lo < x ∧ x < hi)
  (lo :: hi :: cellMids (lo :: hi :: inner))

/-- T.5.2.2.b: also no station along the chain at which no guard has any cover box. -/
def guardSpanParts (R : List RealPart) (d : Design) : Tri :=
  onShield (extentDesign R d) fun c gs =>
    let bs := (guards d).flatMap (coverParts R)
    if (stations bs c.xLo c.xHi).any fun x => decide (c.xLo ≤ x ∧ x ≤ c.xHi) && bs.all (!spansX · x) then .no else coverTri c gs

/-! ### A guard closed round the chain

Seen from the side, boxes that each touch the next, or nearly, and wind round a point of the chain without meeting it, close it in. -/

/-- Directions all round, as rational unit vectors. -/
def ringDirs : List (Rat × Rat) :=
  ([0, 1 / 10, 1 / 5, 3 / 10, 2 / 5, 1 / 2, 2 / 3, 4 / 5, 1].map fun (t : Rat) => ((1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2))).flatMap
    fun v => [(v.1, v.2), (-v.1, v.2), (v.1, -v.2), (-v.1, -v.2)]

/-- The box is wholly to one side of both sprockets, and so of the chain between them. -/
def offChain (c : ChainData) (b : Box) : Bool :=
  ringDirs.any fun n =>
    let far (s : Sprocket) := s.center.x * n.1 + s.center.z * n.2 + s.radius
    let near := min (b.lo.x * n.1) (b.hi.x * n.1) + min (b.lo.z * n.2) (b.hi.z * n.2)
    decide (max (far c.drive) (far c.driven) < near)

/-- The nearest values of two intervals. -/
def nearest1 (alo ahi blo bhi : Rat) : Rat × Rat :=
  if ahi < blo then (ahi, blo) else if bhi < alo then (alo, bhi) else let m := (max alo blo + min ahi bhi) / 2; (m, m)

/-- How often the path crosses, upwards less downwards, the level ray forward from `o`. -/
def crossings (o p q : Rat × Rat) : Int :=
  let ahead := decide (o.1 < p.1 + (q.1 - p.1) * ((o.2 - p.2) / (q.2 - p.2)))
  if p.2 < o.2 ∧ o.2 ≤ q.2 then (if ahead then 1 else 0) else if q.2 < o.2 ∧ o.2 ≤ p.2 then (if ahead then -1 else 0) else 0

/-- From box `a` to box `b`, less than 3 mm away (T.5.2.5) and off the chain: how often that crosses the ray. -/
def stepTo (o : Rat × Rat) (ok : Box → Bool) (a b : Box) : Option Int :=
  let x := nearest1 a.lo.x a.hi.x b.lo.x b.hi.x
  let z := nearest1 a.lo.z a.hi.z b.lo.z b.hi.z
  if (x.2 - x.1) ^ 2 + (z.2 - z.1) ^ 2 < 9 && ok ⟨"", ⟨min x.1 x.2, 0, min z.1 z.2⟩, ⟨max x.1 x.2, 0, max z.1 z.2⟩⟩ then
    let mid (c : Box) := ((c.lo.x + c.hi.x) / 2, (c.lo.z + c.hi.z) / 2)
    some (crossings o (mid a) (x.1, z.1) + crossings o (x.1, z.1) (x.2, z.2) + crossings o (x.2, z.2) (mid b))
  else none

/-- Walk from box to box, noting for each the crossings on the way. Two ways to one box with different counts make a loop round `o`. -/
def ringWalk (o : Rat × Rat) (ok : Box → Bool) : Nat → List (Box × Int) → List (Box × Int) → List Box → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], [] => false
  | n + 1, done, [], b :: rest => ringWalk o ok n done [(b, 0)] rest
  | n + 1, done, (a, w) :: todo, rest =>
    (todo ++ done).any (fun q => match stepTo o ok a q.1 with | some k => decide (w + k ≠ q.2) | none => false) ||
      let next := rest.filterMap fun b => (stepTo o ok a b).map fun k => (b, w + k)
      ringWalk o ok n ((a, w) :: done) (todo ++ next) (rest.filter fun b => (stepTo o ok a b).isNone)

def ringRound (c : ChainData) (ok : Box → Bool) (bs : List Box) : Bool :=
  let us := bs.filter ok
  decide (us.length ≤ 1500) && ringWalk (c.driven.center.x, c.driven.center.z) ok (2 * us.length + 2) [] [] us

/-- The guard's filled boxes that reach over the chain's width go all the way round it. -/
def guardRing (R : List RealPart) (c : ChainData) (gs : List Part) : Bool :=
  ringRound c (offChain c) <| (gs.flatMap (filledParts R)).filterMap fun p =>
    if p.min.y ≤ c.planeY - c.widthMm / 2 ∧ c.planeY + c.widthMm / 2 ≤ p.max.y then some ⟨p.name, p.min, p.max⟩ else none

/-- T.5.2.2.c: also a cover box that low at each end; or no ends. A guard with ends that low has some cover that low, wherever they are. -/
def guardEndsParts (R : List RealPart) (d : Design) : Tri :=
  onShield (extentDesign R d) fun c gs =>
    let bs := (guards d).flatMap (coverParts R)
    if reachesLow c gs c.xLo && reachesLow c gs c.xHi && reachesLow c bs c.xLo && reachesLow c bs c.xHi then .yes
    else if guardRing R c (guards d) then .yes
    else if bs.any fun b => decide (b.min.z ≤ c.low) then .unknown else .no

/-- The width at `x`, by the boxes over it. -/
def widthAt (bs : List Part) (x : Rat) : Rat :=
  let over := bs.filter (spansX · x)
  greatestOf (over.map (·.max.y)) - leastOf (over.map (·.min.y))

/-- T.5.2.7.b: each guard is wide enough by its extent, and nowhere over the chain narrower by its cover. -/
def guardWidthParts (R : List RealPart) (d : Design) : Tri :=
  onShield (extentDesign R d) fun c gs => Tri.ofBool (gs.all (fun g => decide (3 * c.widthMm ≤ g.max.y - g.min.y)) &&
    (guards d).all fun g =>
      let bs := coverParts R g
      (stations bs (max c.xLo (extentPart R g).min.x) (min c.xHi (extentPart R g).max.x)).all fun x =>
        bs.all (!spansX · x) || !decide (c.xLo ≤ x ∧ x ≤ c.xHi) || decide (3 * c.widthMm ≤ widthAt bs x))

/-- What the extra condition is, for the report. -/
structure Special where
  decide : List RealPart → Design → Tri
  extra : String

def specials : List (String × Special) := [
  ("F.8.2.1", ⟨plateParts, "a pass needs filled boxes of the plate's full thickness over at least 90% of its extent"⟩),
  ("F.8.2.2.a", ⟨outlineParts, "a pass needs every end of the bulkhead centrelines in a filled box"⟩),
  ("T.2.8", ⟨restraintParts, "a pass needs one filled box that meets every dimension by itself"⟩),
  ("T.7.2.4", ⟨edgePartsTri, "no edge is excused as shielded by other bodywork"⟩),
  ("T.1.7.4", ⟨gapPartsTri, "a pass needs filled boxes within 3 mm of another panel's; a panel whose cover is farther than that from every other fails"⟩),
  ("T.1.8.6.a", ⟨bottomParts, "a pass needs a filled box at each firewall's bottom edge that meets a filled box of another panel"⟩),
  ("T.1.8.6.d", ⟨grommetPartsTri, "a line without a grommet passes if it clears every cover box of the panel, and fails only if a point of the panel is inside it"⟩),
  ("T.5.2.2.b", ⟨guardSpanParts, "it fails where no cover box of any guard is over a station along the chain"⟩),
  ("T.5.2.2.c", ⟨guardEndsParts, "it fails where no cover box of any guard reaches that low; a guard whose filled boxes, each less than 3 mm from the next (T.5.2.5), go all the way round the chain has no ends and passes"⟩),
  ("T.5.2.7.b", ⟨guardWidthParts, "it fails where a guard's cover boxes over the chain are narrower than that"⟩)]

/-! ## Deciding a rule on the real parts -/

/-- Names in the findings that are not a yes. -/
def named (fs : List Finding) (n : String) : Bool :=
  fs.any fun f => f.verdict != .yes && (hasSub f.subject n || hasSub f.detail n)

/-- One finding for each subject and verdict: the one with the least margin. -/
def tidy (fs : List Finding) : List Finding :=
  fs.foldl (fun acc f =>
    if acc.any fun g => g.subject == f.subject && g.verdict == f.verdict then
      acc.map fun g => if g.subject == f.subject && g.verdict == f.verdict then
        (match g.margin, f.margin with
         | some a, some b => if b < a then f else g
         | _, _ => g) else g
    else acc ++ [f]) []

/-- The first design, of those that can show a pass, on which the check says yes; else the verdict on `failing`, if that is no. -/
def firstYes (decide : Design → Tri) (ds : List Design) (failing : Design) : Tri :=
  if ds.any fun x => decide x == .yes then .yes else if decide failing == .no then .no else .unknown

def namesIn (R : List RealPart) (fs : List Finding) : List String := (R.filter fun r => named fs r.name).map (·.name)

/-- The parts the findings on the extents name. -/
def pick1 (e : CheckEntry) (R : List RealPart) (us : Uses) (d : Design) : List String :=
  namesIn R (e.explain (reshape R (extrasFor e.id R) us .pass d))

/-- Those and the ones the next findings name; every part if none is named. -/
def pick2 (e : CheckEntry) (R : List RealPart) (us : Uses) (d : Design) : Pick :=
  let ns := pick1 e R us d
  if ns.isEmpty then none
  else some (ns ++ namesIn R (e.explain (reshape R (extrasFor e.id R) us (.passFine (some ns)) d)))

/-- The designs that can show a pass, coarse to fine: every part by its extent; the parts the findings name by their cover, twice.
None for T.1.8.2 if a floor panel has no filled box: the driver's feet reach down to the panels' tops. -/
def passDesigns (e : CheckEntry) (R : List RealPart) (us : Uses) (d : Design) : List Design :=
  if e.id = "T.1.8.2" && (partsWith d .floorCloseout).any (fun p => (filledParts R p).isEmpty) then [] else
  let ex := extrasFor e.id R
  [reshape R ex us .pass d, reshape R ex us (.passFine (some (pick1 e R us d))) d, reshape R ex us (.passFine (pick2 e R us d)) d]

def failDesign (e : CheckEntry) (R : List RealPart) (us : Uses) (d : Design) : Design :=
  reshape R (extrasFor e.id R) us (.fail (pick2 e R us d)) d

def andWheels (id : String) (R : List RealPart) (d : Design) (t : Tri) : Tri := t.and (Tri.all (wheelReading id R d) (·.verdict))

/-- The verdict with real parts. -/
def decideReal (R : List RealPart) (e : CheckEntry) (d : Design) : Tri :=
  match specials.lookup e.id, partReadings.lookup e.id with
  | some s, _ => s.decide R d
  | none, some us => andWheels e.id R d (firstYes e.decide (passDesigns e R us d) (failDesign e R us d))
  | none, none => e.decide d

/-- A finding that only the outer bounds show. -/
def notShown (g : Finding) : Finding :=
  if g.verdict == .no then
    { g with verdict := .unknown, detail := g.detail ++ " (on the cover and filled boxes; not shown by the part's points)" }
  else g

/-- `firstYes` with its findings: it stops at the first pass, finds each explanation once and skips a design that is the same as the
one before. -/
def firstLook (e : CheckEntry) (R : List RealPart) (us : Uses) (d : Design) : Tri × List Finding :=
  let ex := extrasFor e.id R
  let d0 := reshape R ex us .pass d
  let bare := e.id = "T.1.8.2" && (partsWith d .floorCloseout).any (fun p => (filledParts R p).isEmpty)
  if !bare && e.decide d0 == .yes then (.yes, e.explain d0)
  else
    let fs0 := e.explain d0
    let ns := namesIn R fs0
    let d1 := reshape R ex us (.passFine (some ns)) d
    if !bare && decide (d1.parts ≠ d0.parts) && e.decide d1 == .yes then (.yes, e.explain d1)
    else
      let fs := if d1.parts = d0.parts then fs0 else e.explain d1
      let k := if ns.isEmpty then none else some (ns ++ namesIn R fs)
      let d2 := reshape R ex us (.passFine k) d
      if !bare && decide (d2.parts ≠ d1.parts) && e.decide d2 == .yes then (.yes, e.explain d2)
      else
        let f := reshape R ex us (.fail k) d
        if e.decide f == Tri.no then (Tri.no, (e.explain f).filter (·.verdict == Tri.no))
        else if bare then (.unknown, [{ subject := "floor", verdict := .unknown, detail := "a floorCloseout panel has no filled boxes in parts.json" }])
        else (.unknown, (if d2.parts = d1.parts then fs else e.explain d2).map notShown)

/-- The verdict (`decideReal`, `lookReal_eq`) and its findings. -/
def lookReal (R : List RealPart) (e : CheckEntry) (d : Design) : Tri × List Finding :=
  match specials.lookup e.id, partReadings.lookup e.id with
  | some s, _ =>
    let v := s.decide R d
    let x := extentDesign R d
    (v, if v == e.decide x then e.explain x else { subject := "real parts", verdict := v, detail := s.extra } :: e.explain x)
  | none, some us =>
    let ws := wheelReading e.id R d
    let r := firstLook e R us d
    (r.1.and (Tri.all ws (·.verdict)), tidy r.2 ++ ws)
  | none, none => (e.decide d, e.explain d)

/-! ## The parts themselves, for the report -/

def coolingRoles : List PartRole := [.engine, .fuelSystem, .coolant]
def panelRoles : List PartRole := [.firewall, .floorCloseout]

/-- The roles a rule reads, for the report's list of stand-ins; a rule that is not here reads every part. -/
def rolesRead : List (String × List PartRole) := [
  ("F.8.2.1", [.antiIntrusionPlate]), ("F.8.2.2.a", [.antiIntrusionPlate]), ("F.8.5.3.b", [.impactAttenuator]),
  ("F.8.5.6.a", [.impactAttenuator]), ("F.8.5.7.a", [.impactAttenuator, .antiIntrusionPlate]), ("F.8.5.7.b", [.impactAttenuator]),
  ("F.8.6.3.a", [.pedalBox, .antiIntrusionPlate]), ("F.8.6.3.b", [.pedalBox]),
  ("F.8.6.3.c", [.pedalBox, .nonCrushable, .lowVoltageBattery, .brakeMasterCylinder, .brakeReservoir]),
  ("F.9.1.1.a", [.fuelSystem]), ("F.9.1.1.b", [.fuelSystem]), ("F.9.1.2", [.fuelSystem]), ("F.9.2", [.fuelSystem]),
  ("T.1.4.4", [.control]), ("T.1.5.1", [.seat]),
  ("T.1.6.3", [.exhaust, .engine, .coolant, .catchCan, .seat] ++ panelRoles),
  ("T.1.7.2", [.floorCloseout, .firewall, .seat, .pedalBox, .antiIntrusionPlate]), ("T.1.7.4", [.floorCloseout]),
  ("T.1.8", [.seat] ++ panelRoles ++ coolingRoles), ("T.1.8.1.a", [.seat] ++ panelRoles ++ coolingRoles),
  ("T.1.8.2", [.steeringColumn, .pedalBox, .catchCan, .lowVoltageBattery] ++ panelRoles ++ coolingRoles),
  ("T.1.8.6.a", panelRoles), ("T.1.8.6.d", panelRoles), ("T.2.8", [.headRestraint]), ("T.2.8.3", [.headRestraint]),
  ("T.2.8.5", [.headRestraint]), ("T.3.1.9", [.brakeMasterCylinder, .brakeReservoir, .pedalBox]),
  ("T.5.2.2.b", [.chainGuard]), ("T.5.2.2.c", [.chainGuard]), ("T.5.2.7.b", [.chainGuard]), ("T.5.2.7.c", [.chainGuard]),
  ("T.5.5.4", .seat :: liquidRoles), ("T.5.6.1", [.catchCan]), ("T.5.6.2.b", [.catchCan, .firewall]), ("T.5.6.3", [.catchCan]),
  ("T.5.6.4", [.catchCan]), ("T.5.6.5", [.catchCan]), ("T.7.2.4", [.bodywork]), ("T.7.4", [.bodywork, .aeroDevice]),
  ("T.7.5", [.aeroDevice, .headRestraint]), ("T.7.6", [.aeroDevice, .headRestraint]), ("T.7.7.1", [.aeroDevice, .headRestraint]),
  ("T.7.7.2", [.bodywork, .headRestraint]), ("T.9.2.1", [.lowVoltageBattery]), ("IC.1.2", [.airIntake, .fuelSystem]),
  ("IC.2.2", [.airIntake]), ("IC.5.4.2.a", [.fuelSystem]), ("IC.5.4.3", [.fuelSystem]), ("IC.5.6.3", [.bodywork]),
  ("IC.7.2.3", [.exhaust])]

def geometryRules : List String := partReadings.map (·.1) ++ specials.map (·.1)

/-- Layout boxes that should have a real part and do not. -/
def boxOnly (R : List RealPart) (d : Design) : List Part := d.parts.filter fun p => p.role != .jackingPoint && (realOf R p).isNone

def roleOf (d : Design) (r : RealPart) : PartRole :=
  if r.extra then r.role else ((d.parts.find? (·.name == r.name)).map (·.role)).getD .other

/-- For a rule that reads boxes: the parts it reads that are not the exact part, and those that are only a box. -/
def partsNote (R : List RealPart) (d : Design) (id : String) : List (String × List String) :=
  if !geometryRules.contains id then [] else
  let reads (r : PartRole) : Bool := match rolesRead.lookup id with
    | some rs => rs.contains r
    | none => true
  let of (m : PartMatch) := (R.filter fun r => r.tyre.isNone && r.fit == m && reads (roleOf d r)).map (·.name)
  [("standIn", of .standIn), ("simplified", of .simplified), ("boxOnly", ((boxOnly R d).filter (reads ·.role)).map (·.name))].filter
    (!·.2.isEmpty)

/-- How far `[lo, hi]` sticks out of `[lo', hi']`, each side of each axis. -/
def overhang (r out : Box) : List (String × Rat) :=
  [("-x", out.lo.x - r.lo.x), ("+x", r.hi.x - out.hi.x), ("-y", out.lo.y - r.lo.y), ("+y", r.hi.y - out.hi.y),
   ("-z", out.lo.z - r.lo.z), ("+z", r.hi.z - out.hi.z)]

/-- The box a part must be in: its layout box, or for a tyre its wheel's. -/
def homeOf (d : Design) (r : RealPart) : Option Box :=
  match r.tyre with
  | some pos => (d.wheels.find? (·.position == pos)).map fun w =>
      ⟨r.name, ⟨w.center.x - w.radius, w.center.y - w.width / 2, w.center.z - w.radius⟩,
        ⟨w.center.x + w.radius, w.center.y + w.width / 2, w.center.z + w.radius⟩⟩
  | none => if r.extra then none else (d.parts.find? (·.name == r.name)).map fun p => ⟨p.name, p.min, p.max⟩

/-- The part's extent is within its box, to `onTol` (0.001 mm). -/
def insideTri (d : Design) (r : RealPart) : Tri :=
  match homeOf d r with
  | some b => Tri.ofBool ((overhang r.extent b).all fun s => decide (s.2 ≤ onTol))
  | none => .yes

def partRow (id text statement : String) (d : Design) (f : Design → List Finding) : RuleResult :=
  let fs := f d
  let e : CheckEntry := { id, statement, decide := fun d => Tri.all (f d) (·.verdict), explain := f }
  let v := Tri.all fs (·.verdict)
  { id, text, status := if v == .yes then .pass else if v == .no then .fail else .undetermined, note := "",
    readings := [{ entry := e, verdict := v, findings := fs }] }

def insideFindings (R : List RealPart) (d : Design) : List Finding :=
  R.filter (fun r => !r.extra) |>.map fun r =>
    let out := ((homeOf d r).map (overhang r.extent)).getD []
    let bad := out.filter fun s => decide (onTol < s.2)
    { subject := r.name, verdict := insideTri d r,
      detail := if bad.isEmpty then "inside its box" else "sticks out of its box: " ++ ", ".intercalate (bad.map fun s => s!"{s.1} by {fmt3 s.2} mm"),
      value := some (ratF (greatestOf (out.map (·.2)))), bound := some (.atMost (ratF onTol)), unit := "mm" }

/-- The least and greatest of each coordinate, over the points. -/
def pointsHull (vs : List Vec3) : Box :=
  let xs := vs.map (·.x)
  let ys := vs.map (·.y)
  let zs := vs.map (·.z)
  ⟨"", ⟨leastOf xs, leastOf ys, leastOf zs⟩, ⟨greatestOf xs, greatestOf ys, greatestOf zs⟩⟩

def boxInside (g : Rat) (b out : Box) : Bool :=
  decide (out.lo.x - g ≤ b.lo.x ∧ b.hi.x ≤ out.hi.x + g ∧ out.lo.y - g ≤ b.lo.y ∧ b.hi.y ≤ out.hi.y + g ∧
    out.lo.z - g ≤ b.lo.z ∧ b.hi.z ≤ out.hi.z + g)

/-! ### Finding a point's cover box

Every point is looked up among up to 5000 cover boxes. An index of places in the list says which to try first; the answer does not depend
on it (`inCover_eq`). -/

def gridCell : Rat := 16

def cellOf (v : Vec3) : Int × Int × Int := ((v.x / gridCell).floor, (v.y / gridCell).floor, (v.z / gridCell).floor)

/-- Places of boxes by the cells they are in, and those of boxes in more than 64 cells. -/
structure CoverIndex where
  near : Std.HashMap (Int × Int × Int) (List Nat) := {}
  large : List Nat := []

def coverIndex (bs : Array Box) : CoverIndex :=
  (List.range bs.size).foldl (fun ix i => match bs[i]? with
    | none => ix
    | some b =>
      let (x, y, z) := cellOf b.lo
      let (x', y', z') := cellOf b.hi
      let (nx, ny, nz) := ((x' - x + 1).toNat, (y' - y + 1).toNat, (z' - z + 1).toNat)
      if 64 < nx * ny * nz then { ix with large := i :: ix.large }
      else { ix with near := (List.range nx).foldl (fun m a => (List.range ny).foldl (fun m b => (List.range nz).foldl (fun m c =>
        m.alter (x + (a : Nat), y + (b : Nat), z + (c : Nat)) fun l => some (i :: l.getD [])) m) m) ix.near }) {}

/-- The point is in a cover box, or within `g` of one. -/
def inCover (g : Rat) (cover : List Box) (bs : Array Box) (ix : CoverIndex) (v : Vec3) : Bool :=
  let ok := boxInside g (pointBox "" v)
  let at_ (i : Nat) : Bool := match bs[i]? with | some b => ok b | none => false
  (ix.near.getD (cellOf v) []).any at_ || ix.large.any at_ || cover.any ok

def tubePrefix : String := "frame "

/-- The space round a member's nodes, grown by its outer diameter on every side. Bent members have arcs outside their nodes: grown by their
length too. -/
def memberSpace (d : Design) (m : Member) : Box :=
  let ps := m.nodeSeq.map d.pos
  let h := pointsHull ps
  let g := m.profile.od + (if ps.length ≤ 2 then 0 else (h.hi.x - h.lo.x) + (h.hi.y - h.lo.y) + (h.hi.z - h.lo.z))
  { h with lo := h.lo - ⟨g, g, g⟩, hi := h.hi + ⟨g, g, g⟩ }

/-- An entry named "frame ID", fixed to the body, that lies on the frame's member ID is that tube. -/
def isTube (d : Design) (r : RealPart) : Bool :=
  r.body && r.wheel.isNone && r.role == .other && d.members.any fun m => tubePrefix ++ m.id == r.name && boxInside 0 r.extent (memberSpace d m)

/-- A part given as the steering wheel, fixed to the body and within its outer radius of the centre along each axis, is the steering wheel. -/
def isSteeringWheel (d : Design) (r : RealPart) : Bool :=
  r.steering && r.body && r.wheel.isNone && d.steeringWheel.any fun w =>
    let g := w.outerRadius
    boxInside 0 r.extent ⟨"", w.center - ⟨g, g, g⟩, w.center + ⟨g, g, g⟩⟩

def tagParts (d : Design) (R : List RealPart) : List RealPart :=
  R.map fun r => { r with tube := isTube d r, steeringAt := isSteeringWheel d r }

/-- Named as a tube, but not on it. -/
def looseTubes (R : List RealPart) (d : Design) : List RealPart :=
  R.filter fun r => !r.tube && d.members.any fun m => tubePrefix ++ m.id == r.name

def coveredFindings (R : List RealPart) (d : Design) : List Finding :=
  (looseTubes R d).map (fun r => { subject := r.name, verdict := .unknown, detail := "it is not on the frame member of that name: read as a part" }) ++
  (R.filter fun r => r.steering && !r.steeringAt).map (fun r =>
    { subject := r.name, verdict := .unknown, detail := "given as the steering wheel, but not where design.json has it: read as a part" }) ++
  match boxOnly R d with
  | [] => [{ subject := "layout boxes", verdict := .yes, detail := "each has a real part" }]
  | ps => ps.map fun p => { subject := p.name, verdict := .unknown, detail := "no entry in parts.json: the rules read its layout box" }

def fitFindings (R : List RealPart) : List Finding :=
  match R.filter (·.fit != .exact) with
  | [] => [{ subject := "parts", verdict := .yes, detail := "every part is the exact part" }]
  | rs => rs.map fun r => { subject := r.name, verdict := .unknown, detail :=
      (if r.fit == .standIn then "a similar part stands in for it" else "a simplified shape stands in for it") ++
        ": a pass that reads it is not a pass of the bought part" }

def sealFindings (R : List RealPart) : List Finding :=
  match R.flatMap fun r => r.sealedHoles.map (r, ·) with
  | [] => [{ subject := "closed holes", verdict := .yes, detail := "none is given" }]
  | hs => hs.map fun (r, h, good) => { subject := r.name, verdict := if good then .yes else .unknown, detail :=
      s!"hole from {vecStr h.box.lo} to {vecStr h.box.hi} " ++ if good then s!"closed round {h.filler}: read as solid; its seal needs evidence"
        else s!"is not shown to be filled by {h.filler}: read as open for a pass" }

/-- Not rules of the book: what `parts.json` says about the parts, reported with every run that reads it. -/
def partRows (R : List RealPart) (d : Design) : List RuleResult := [
  partRow "PARTS.1" "(not an FSAE rule) Every real part lies inside its layout box, and every tyre and rim inside its wheel's."
    "the extent of each part in parts.json is within its layout box on every side, to 0.001 mm; a tyre's or rim's within the box round its wheel" d (insideFindings R),
  partRow "PARTS.2" "(not an FSAE rule) Every layout box has a real part."
    "every layout box but a jackingPoint has an entry in parts.json, and every entry named as a frame tube, or given as the steering wheel, is where design.json has it" d (coveredFindings R),
  partRow "PARTS.3" "(not an FSAE rule) Every real part is the part that will be on the car."
    "every entry in parts.json has match exact" d fun _ => fitFindings R,
  partRow "PARTS.4" "(not an FSAE rule) Every hole given as closed in a firewall or floor has the named part in it."
    ("the named part's cover boxes go right through the hole, which is at most 10 mm larger than them on each side and at most 100 mm wide; " ++
      "the grommet or sealant that closes the rest is taken from the entry") d fun _ => sealFindings R]

/-- Add the rows about the parts, and to each rule the parts it reads that are not the exact ones. -/
def withParts (R : List RealPart) (d : Design) (run : Run) : Run :=
  { run with rules := partRows R d ++ run.rules.map fun r => { r with parts := partsNote R d r.id } }

end Fsae
