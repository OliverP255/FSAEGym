import Fsae.Rules.PowertrainSystems

/-!
# T.1.8.2: no line of sight, in any direction, from the driver to fuel, oil or coolant

A straight segment from the driver to a part is blocked where it meets a firewall or Floor Closeout box.

To show that every segment between two boxes is blocked, `hidden` puts the part in a room: half spaces whose faces lie
on panels. A segment from outside enters the room through a face, at a point that `entryBox` bounds. What the panels leave
open of that box must itself be hidden from the driver. `cover` halves the boxes where one room is not enough. The rooms
and the places to halve are only suggestions: every condition the proof uses is checked.

To show that a part is visible, `sightWitness` finds one segment, among a grid of points, that misses every panel.
-/

namespace Fsae

inductive Coord where
  | x | y | z
  deriving DecidableEq, Repr, Inhabited

def Coord.all : List Coord := [.x, .y, .z]

def Vec3.on (p : Vec3) : Coord → Rat
  | .x => p.x
  | .y => p.y
  | .z => p.z

def Vec3.put (p : Vec3) (k : Coord) (v : Rat) : Vec3 :=
  match k with
  | .x => { p with x := v }
  | .y => { p with y := v }
  | .z => { p with z := v }

/-- A half space: at most `c` along the axis if `up`, at least `c` otherwise. -/
structure Face where
  axis : Coord
  up : Bool
  c : Rat
  deriving Repr, Inhabited

/-- How far inside the face the innermost point of the box is; negative if the whole box is outside. -/
def Face.most (h : Face) (b : Box) : Rat := if h.up then h.c - b.lo.on h.axis else b.hi.on h.axis - h.c
def Face.least (h : Face) (b : Box) : Rat := if h.up then h.c - b.hi.on h.axis else b.lo.on h.axis - h.c

/-! ## What panels leave open of a box -/

def peel (w : Box) : List Coord → Box → List Box
  | [], _ => []
  | k :: ks, r =>
    (if r.lo.on k < w.lo.on k then [{ r with hi := r.hi.put k (min (r.hi.on k) (w.lo.on k)) }] else []) ++
    (if w.hi.on k < r.hi.on k then [{ r with lo := r.lo.put k (max (r.lo.on k) (w.hi.on k)) }] else []) ++
    peel w ks { r with lo := r.lo.put k (max (r.lo.on k) (w.lo.on k)), hi := r.hi.put k (min (r.hi.on k) (w.hi.on k)) }

def minusBox (w r : Box) : List Box :=
  if Coord.all.any fun k => decide (r.hi.on k < w.lo.on k ∨ w.hi.on k < r.lo.on k) then [r] else peel w Coord.all r

def minusAll (ws : List Box) (rs : List Box) : List Box := ws.foldl (fun rs w => rs.flatMap (minusBox w)) rs

/-! ## A segment that misses a panel -/

/-- The stretch of the segment, as fractions, that is between the panel's faces on one axis. -/
def stretch (w : Box) (p q : Vec3) (t : Rat × Rat) (k : Coord) : Rat × Rat :=
  let d := q.on k - p.on k
  if d = 0 then (if w.lo.on k ≤ p.on k ∧ p.on k ≤ w.hi.on k then t else (1, 0))
  else
    let a := (w.lo.on k - p.on k) / d
    let b := (w.hi.on k - p.on k) / d
    (max t.1 (min a b), min t.2 (max a b))

def missesBox (w : Box) (p q : Vec3) : Bool :=
  let t := Coord.all.foldl (stretch w p q) (0, 1)
  decide (t.2 < t.1)

/-! ## Rooms -/

/-- The largest fraction of the way from the part (0) to the driver (1) at which a segment can still be in the room. -/
def roomReach (A B : Box) (hs : List Face) : Rat :=
  hs.foldl (fun w g => if g.most A < 0 then min w (g.most B / (g.most B - g.most A)) else w) 1

def clipFace (b : Box) (g : Face) : Box :=
  if g.up then { b with hi := b.hi.put g.axis (min (b.hi.on g.axis) g.c) }
  else { b with lo := b.lo.put g.axis (max (b.lo.on g.axis) g.c) }

def mixV (f : Rat → Rat → Rat) (a b : Vec3) (u v : Rat) : Vec3 :=
  let at_ := fun (p q : Rat) => f (p + u * (q - p)) (p + v * (q - p))
  ⟨at_ b.x a.x, at_ b.y a.y, at_ b.z a.z⟩

/-- Holds every point of the room where a segment is a fraction between `u` and `v` of the way from `B` to `A`. -/
def entryBox (A B : Box) (hs : List Face) (h : Face) (u v : Rat) : Box :=
  let b := hs.foldl clipFace ⟨"", mixV min A.lo B.lo u v, mixV max A.hi B.hi u v⟩
  { b with lo := b.lo.put h.axis h.c, hi := b.hi.put h.axis h.c }

/-- Where segments may enter the room through this face without meeting a panel. -/
def leaks (ws : List Box) (A B : Box) (hs : List Face) (v : Rat) (h : Face) : List Box :=
  if 0 < h.least A then [] else
  let u := h.least B / (h.least B - h.least A)
  if v < u then [] else minusAll ws [entryBox A B hs h u v]

/-- Panel faces that rooms may use, on one axis: lower faces and upper faces. -/
structure Planes where
  axis : Coord
  down : List Rat
  up : List Rat

def thinPanel : Rat := 25

/-- Panels given in pieces: a segment between them is then likely, and quicker to find than a proof that there is none. -/
def inPieces (ws : List Box) : Bool := decide (16 < ws.length)

/-- With more thin boxes than this on an axis, or panels given in pieces, only `fewPlanes` faces each way are tried, of the largest boxes.
Any choice is sound. -/
def maxThin : Nat := 12
def fewPlanes : Nat := 3

def faceArea (k : Coord) (w : Box) : Rat :=
  (Coord.all.filter (· ≠ k)).foldl (fun a j => a * (w.hi.on j - w.lo.on j)) 1

def planesOf (ws : List Box) : List Planes := Coord.all.map fun k =>
  let all := ws.filter fun w => decide (w.hi.on k - w.lo.on k ≤ thinPanel)
  let few := decide (maxThin < all.length) || inPieces ws
  let thin := if few then all.mergeSort fun a b => decide (faceArea k b ≤ faceArea k a) else all
  let pick (f : Box → Rat) := let cs := (thin.map f).eraseDups; if few then cs.take fewPlanes else cs
  ⟨k, (pick (·.lo.on k)).mergeSort (fun a b => decide (b ≤ a)), (pick (·.hi.on k)).mergeSort (fun a b => decide (a ≤ b))⟩

/-- Rooms that hold the box, the tightest first. -/
def roomsFor (ps : List Planes) (B : Box) : List (List Face) :=
  ps.foldr (fun p rest =>
    let lows := (p.down.filter fun c => decide (c ≤ B.lo.on p.axis)).map (fun c => [Face.mk p.axis false c]) ++ [[]]
    let ups := (p.up.filter fun c => decide (B.hi.on p.axis ≤ c)).map (fun c => [Face.mk p.axis true c]) ++ [[]]
    lows.flatMap fun l => ups.flatMap fun u => rest.map fun r => l ++ u ++ r) [[]]

def maxLeaks : Nat := 1

/-- The leaks through these faces, unless there are more than `k`. -/
def fewLeaks (ws : List Box) (A B : Box) (hs : List Face) (v : Rat) : Nat → List Face → Option (List Box)
  | _, [] => some []
  | k, h :: rest =>
    let ls := leaks ws A B hs v h
    if ls.length ≤ k then (fewLeaks ws A B hs v (k - ls.length) rest).map (ls ++ ·) else none

def Box.mid (b : Box) : Vec3 := ⟨(b.lo.x + b.hi.x) / 2, (b.lo.y + b.hi.y) / 2, (b.lo.z + b.hi.z) / 2⟩

/-- The segment between the middles meets a panel. If it does not, there is no use in looking for rooms. -/
def middlesBlocked (ws : List Box) (A B : Box) : Bool := ws.any fun w => !missesBox w A.mid B.mid

/-- Every segment from `A` to `B` meets a panel. `A` is wholly on or beyond one face of the room. -/
def hidden (ws : List Box) (ps : List Planes) : Nat → Box → Box → Bool
  | 0, _, _ => false
  | n + 1, A, B => (roomsFor ps B).any fun hs =>
    hs.any (fun h => decide (h.most A ≤ 0)) && hs.all (fun h => decide (0 ≤ h.least B)) &&
      (let v := roomReach A B hs
       match fewLeaks ws A B hs v (if n = 0 then 0 else maxLeaks) hs with
       | some ls => ls.all (middlesBlocked ws A) && ls.all (hidden ws ps n A)
       | none => false)

/-! ## Parts, and halving -/

/-- A box, or a straight run of a line of radius `r`. -/
inductive SightCell where
  | box (b : Box)
  | run (a b : Vec3) (r : Rat)

def SightCell.shell : SightCell → Box
  | .box b => b
  | .run a b r =>
    let s := segBox a b
    ⟨"", ⟨s.lo.x - r, s.lo.y - r, s.lo.z - r⟩, ⟨s.hi.x + r, s.hi.y + r, s.hi.z + r⟩⟩

/-- Where to halve a cell: across an axis, or along a run. -/
inductive SightCut where
  | across (k : Coord) (c : Rat)
  | along (t : Rat)

def below (b : Box) (k : Coord) (c : Rat) : Box := { b with hi := b.hi.put k c }
def above (b : Box) (k : Coord) (c : Rat) : Box := { b with lo := b.lo.put k c }

def SightCell.halves : SightCell → SightCut → Option (SightCell × SightCell)
  | .box b, .across k c => some (.box (below b k c), .box (above b k c))
  | .run a b r, .along t => if 0 < t ∧ t < 1 then some (.run a (lerp a b t) r, .run (lerp a b t) b r) else none
  | _, _ => none

def widest (b : Box) : Coord × Rat :=
  Coord.all.foldl (fun m k => let d := b.hi.on k - b.lo.on k; if m.2 < d then (k, d) else m) (.x, b.hi.x - b.lo.x)

/-- The panel plane that cuts deepest into a box, at least half a millimetre in. Runs are halved in the middle. -/
def planeCut (ps : List Planes) : SightCell → Option SightCut
  | .run _ _ _ => none
  | .box b =>
    let cand := ps.flatMap fun p => (p.down ++ p.up).map fun v =>
      (min (v - b.lo.on p.axis) (b.hi.on p.axis - v), SightCut.across p.axis v)
    (cand.foldl (fun (m : Option (Rat × SightCut)) x => if (m.map (·.1)).getD (1 / 2) < x.1 then some x else m) none).map (·.2)

def midCut (c : SightCell) : SightCut :=
  match c with
  | .box b => let k := (widest b).1; .across k ((b.lo.on k + b.hi.on k) / 2)
  | .run _ _ _ => .along (1 / 2)

/-- Halve the driver's box when it is much the wider. -/
def cutDriver (A : Box) (c : SightCell) : Bool :=
  decide ((match c with | .box _ => 2 | .run _ _ _ => 6) * (widest c.shell).2 ≤ (widest A).2)

def halvings : Nat := 12

/-- One room, or rooms whose leaks are hidden by further rooms. One room is much the faster to try. -/
def hiddenAny (ws : List Box) (ps : List Planes) (A B : Box) : Bool := hidden ws ps 1 A B || hidden ws ps 2 A B

/-- Halved pieces of a run longer than this (mm) are tried with one room only, which is faster. -/
def shortRun : Rat := 25

def cellHidden (ws : List Box) (ps : List Planes) (n : Nat) (A : Box) (c : SightCell) : Bool :=
  match c with
  | .box b => hiddenAny ws ps A b
  | .run _ _ _ =>
    if n < halvings ∧ shortRun < (widest c.shell).2 then hidden ws ps 1 A c.shell else hiddenAny ws ps A c.shell

/-- The tries left of `m` if every piece is shown to be hidden; none if one is not, or the tries run out. -/
def cover (ws : List Box) (ps : List Planes) : Nat → Nat → Box → SightCell → Option Nat
  | 0, m, A, c => if cellHidden ws ps 0 A c then some m else none
  | n + 1, m, A, c =>
    if m = 0 || !middlesBlocked ws A c.shell then none
    else if cellHidden ws ps (n + 1) A c then some (m - 1)
    else match planeCut ps c, cutDriver A c with
      | none, true =>
        let k := (widest A).1
        let v := (A.lo.on k + A.hi.on k) / 2
        (cover ws ps n (m - 1) (below A k v) c).bind fun m => cover ws ps n m (above A k v) c
      | cut, _ =>
        match c.halves (cut.getD (midCut c)) with
        | some (c1, c2) => (cover ws ps n (m - 1) A c1).bind fun m => cover ws ps n m A c2
        | none => none

/-- The most pieces to try for one cell. Any number is sound. -/
def tries : Nat := 200

/-- How often to halve: less with many panel boxes, where each try takes longer. Any number is sound. -/
def depthFor (ws : List Box) : Nat := if ws.length ≤ 12 then halvings else 5

/-! ## A segment that misses every panel -/

def boxPoints (b : Box) : List Vec3 :=
  let three := fun (l h : Rat) => if l = h then [l] else [l, h, (l + h) / 2]
  ((three b.lo.x b.hi.x).flatMap fun x => (three b.lo.y b.hi.y).flatMap fun y => (three b.lo.z b.hi.z).map fun z =>
    (⟨x, y, z⟩ : Vec3)).filter fun p => Coord.all.all fun k => decide (b.lo.on k ≤ p.on k ∧ p.on k ≤ b.hi.on k)

def runFractions : List Rat := [0, 1, 1 / 2, 1 / 4, 3 / 4]

def SightCell.points : SightCell → List Vec3
  | .box b => boxPoints b
  | .run a b _ => runFractions.map (lerp a b)

/-- Only the middle of a box, for a part given in many: their corners lie close together. -/
def SightCell.somePoints (few : Bool) (c : SightCell) : List Vec3 :=
  match few, c with
  | true, .box b => (boxPoints b).getLast?.toList
  | _, c => c.points

/-- The first segment that misses every box. The box that stopped the last one is tried first. -/
def firstClear (ws : List Box) : Option Box → List (Vec3 × Vec3) → Option (Vec3 × Vec3)
  | _, [] => none
  | last, s :: rest =>
    if (last.map fun w => !missesBox w s.1 s.2).getD false then firstClear ws last rest
    else match ws.find? fun w => !missesBox w s.1 s.2 with
      | some w => firstClear ws (some w) rest
      | none => some s

def SightCell.ok : SightCell → Bool
  | .box _ => true
  | .run _ _ r => decide (0 ≤ r)

/-- The panels that touch the box round the driver box and the cell; no segment between the two meets the others. -/
def panelsNear (ws : List Box) (A : Box) (c : SightCell) : List Box :=
  let b := c.shell
  ws.filter fun w => Coord.all.all fun k => decide (min (A.lo.on k) (b.lo.on k) ≤ w.hi.on k ∧ w.lo.on k ≤ max (A.hi.on k) (b.hi.on k))

/-- A segment, among the points tried, that misses every panel. -/
def sightWitness (ws : List Box) (few : Bool) (A : Box) (c : SightCell) : Option (Vec3 × Vec3) :=
  (firstClear (panelsNear ws A c) none ((boxPoints A).flatMap fun p => (c.somePoints few).map fun q => (p, q))).filter fun s =>
    ws.all fun w => missesBox w s.1 s.2

/-- Every segment between the two is shown to meet a panel, with so many halvings at most. -/
def hiddenIn (most : Nat) (ws : List Box) (A : Box) (c : SightCell) : Bool :=
  let near := panelsNear ws A c
  c.ok && (cover near (planesOf (if inPieces ws then near else ws)) (min most (depthFor near)) tries A c).isSome

def shownHidden (ws : List Box) (A : Box) (c : SightCell) : Bool := hiddenIn halvings ws A c

def hullCell (cs : List SightCell) : Box :=
  let bs := cs.map (·.shell)
  let b := bs.headD ⟨"", ⟨0, 0, 0⟩, ⟨0, 0, 0⟩⟩
  bs.foldl (fun h b => ⟨"", ⟨min h.lo.x b.lo.x, min h.lo.y b.lo.y, min h.lo.z b.lo.z⟩, ⟨max h.hi.x b.hi.x, max h.hi.y b.hi.y, max h.hi.z b.hi.z⟩⟩) b

def holdsBox (h b : Box) : Bool := Coord.all.all fun k => decide (h.lo.on k ≤ b.lo.on k ∧ b.hi.on k ≤ h.hi.on k)

/-- The cells are hidden: one box round them all is, or each half of the list. -/
def allHidden (ws : List Box) (A : Box) : Nat → List SightCell → Bool
  | 0, cs => cs.all (shownHidden ws A)
  | n + 1, cs =>
    if cs.length ≤ 1 then cs.all (shownHidden ws A) else
    let h := hullCell cs
    (cs.all (fun c => c.ok && holdsBox h c.shell) && hiddenIn 1 ws A (.box h)) ||
      (allHidden ws A n (cs.take (cs.length / 2)) && allHidden ws A n (cs.drop (cs.length / 2)))

def manyCells (cs : List SightCell) : Bool := decide (8 < cs.length)

/-- No segment from any of the boxes to any of the parts' cells. Either search may come first: it stops at the first one found or not shown. -/
def sightTri (ws As : List Box) (qs : List (List SightCell)) : Tri :=
  let clear := fun (_ : Unit) => qs.any fun cs => As.any fun A => cs.any fun c => (sightWitness ws (manyCells cs) A c).isSome
  let hid := fun (_ : Unit) => qs.all fun cs => As.all fun A => allHidden ws A 12 cs
  if inPieces ws then (if clear () then .no else if hid () then .yes else .unknown)
  else if hid () then .yes else if clear () then .no else .unknown

/-! ## The driver, the parts and the entry -/

/-- Half the width of the driver at the shoulders, arms and elbows, at the legs, and at the neck (mm). The template is a side
view, so these are assumptions of the reading. -/
def armHalfWidth : Rat := 250
def legHalfWidth : Rat := 200
def neckHalfWidth : Rat := 100
/-- Hips to pedals, if no pedal box is drawn: the template's minimum. -/
def legReach : Rat := 915

/-- The driver less than 100 mm above the bottom of the helmet, as boxes round the 95th percentile template. -/
def driverBoxes (d : Design) (t : DriverTemplate) : List Box :=
  let H := t.hip
  let S := t.shoulder
  let C := t.head
  let helmet := C.z - 150
  let floor := (partsWith d .floorCloseout).foldl (fun z f => min z f.max.z) (H.z - 100)
  let wheel := (partsWith d .steeringColumn).foldl (fun x c => max x c.min.x) (H.x + 100)
  let feet := match partsWith d .pedalBox with
    | [] => H.x + legReach
    | ps => ps.foldl (fun x p => max x p.max.x) (H.x + 100)
  let knee := (H.x + feet) / 2
  let torso := [0, 1, 2, 3].map fun (i : Rat) =>
    let s := segBox (lerp H S (i / 4)) (lerp H S ((i + 1) / 4))
    (⟨s!"torso {fmt3 (i + 1)}", ⟨s.lo.x - 100, -armHalfWidth, s.lo.z - 100⟩, ⟨s.hi.x + 100, armHalfWidth, s.hi.z + 100⟩⟩ : Box)
  torso ++ [
    ⟨"arms", ⟨S.x, -armHalfWidth, H.z + 100⟩, ⟨wheel, armHalfWidth, S.z + 100⟩⟩,
    ⟨"neck", ⟨min C.x S.x - 100, -neckHalfWidth, S.z⟩, ⟨max C.x S.x + 100, neckHalfWidth, helmet⟩⟩,
    ⟨"head, lower 50 mm", ⟨C.x - 112, -112, helmet⟩, ⟨C.x + 112, 112, helmet + 50⟩⟩,
    ⟨"head, next 50 mm", ⟨C.x - 142, -142, helmet + 50⟩, ⟨C.x + 142, 142, helmet + 100⟩⟩,
    ⟨"thighs", ⟨H.x, -legHalfWidth, H.z - 100⟩, ⟨knee, legHalfWidth, H.z + 250⟩⟩,
    ⟨"lower legs", ⟨knee, -legHalfWidth, floor⟩, ⟨feet, legHalfWidth, H.z + 250⟩⟩]

/-- Parts T.1.8.1.a names: fuel, coolant and engine boxes, their catch cans, and a lithium battery. -/
def sightRole (d : Design) (p : Part) : Bool :=
  hazardousRoles.contains p.role ||
  (p.role == .catchCan && (p.catchSystem == some .coolant || p.catchSystem == some .engineOil)) ||
  (p.role == .lowVoltageBattery && decide ((electricOf d).chemistry = some .lithium))

def sightParts (d : Design) : List (String × List SightCell) :=
  ((d.parts.filter (sightRole d)).map fun p => (p.name, [.box (pedalBoxOf p)])) ++
  ((linesOf d firewallSystems).map fun l => (s!"line {l.id}", l.runs.map fun s => .run s.1 s.2 l.r))

/-- The parts named, each with all its boxes: a real part may be given in many. -/
def sightGroups (d : Design) : List (String × List SightCell) :=
  ((sightParts d).map (·.1)).eraseDups.map fun n => (n, ((sightParts d).filter (·.1 == n)).flatMap (·.2))

def sightPanels (d : Design) : List Box := (partsWith d .firewall ++ partsWith d .floorCloseout).map pedalBoxOf

def sightRow (ws : List Box) (n : String) (A : Box) (cs : List SightCell) : Finding :=
  match cs.findSome? (sightWitness ws (manyCells cs) A) with
  | some s => { subject := s!"{n} from {A.name}", verdict := .no,
                detail := s!"visible: the segment from {vecStr s.1} to {vecStr s.2} meets no firewall or floor closeout" }
  | none => { subject := s!"{n} from {A.name}", verdict := .unknown, detail := "not shown to be hidden; no visible segment among the points tried" }

/-- The driver boxes a part is not hidden from. With many panel boxes, it is listed from where it is seen or, if from nowhere, once. -/
def sightRows (ws As : List Box) (n : String) (cs : List SightCell) : List Finding :=
  let seen := if inPieces ws then (As.map fun A => sightRow ws n A cs).filter (·.verdict == .no) else []
  let rows := if !seen.isEmpty then seen
    else if inPieces ws then ((As.find? fun A => !allHidden ws A 12 cs).map fun A => sightRow ws n A cs).toList
    else (As.filter fun A => !allHidden ws A 12 cs).map fun A => sightRow ws n A cs
  if rows.isEmpty then [{ subject := n, verdict := .yes, detail := "hidden from the whole driver region" }] else rows

def L_T_1_8_2 : CheckEntry where
  id := "T.1.8.2"
  statement := "every straight segment, in any direction, from the driver to a drawn fuel, coolant or engine box, a coolant or engine oil " ++
    "catch can, a lithium battery, or a listed fuel, coolant or oil line meets a firewall or floorCloseout box. The driver is boxes " ++
    "round driver95, up to 100 mm above the helmet's bottom: torso along hip to shoulder, 100 mm to each side in side view, and arms to " ++
    "the steering column's rear end, both 500 mm wide; neck 200 mm wide; helmet circle; legs to the pedal box, up to 250 mm above the " ++
    "hip, 400 mm wide. The widths are assumed. Bodywork, tubes and the seat do not block; openings in a panel are not modelled. It " ++
    "fails on a segment that misses every panel; parts that are not drawn need evidence"
  decide d := match d.driverTemplate with
    | none => .unknown
    | some t =>
      if (partsWith d .firewall).isEmpty || (sightParts d).isEmpty then .unknown
      else sightTri (sightPanels d) (driverBoxes d t) ((sightGroups d).map (·.2))
  explain d := match d.driverTemplate with
    | none => [{ subject := "driver", verdict := .unknown, detail := "no driver95 template in the layout" }]
    | some t =>
      if (partsWith d .firewall).isEmpty then [{ subject := "firewall", verdict := .unknown, detail := "no part is tagged firewall" }]
      else if (sightParts d).isEmpty then [{ subject := "parts", verdict := .unknown, detail := "no part named in T.1.8.1.a is drawn" }]
      else
        (sightGroups d).flatMap fun q => sightRows (sightPanels d) (driverBoxes d t) q.1 q.2

def sightChecks : List CheckEntry := [L_T_1_8_2]

end Fsae
