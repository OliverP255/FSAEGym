import Chassis.Rules.LapPosition

/-!
# T.1.1 Cockpit Opening and T.1.2 Internal Cross Section templates

Template shapes from the rule figures (mm):

* T.1.1: a convex hexagon held horizontally, front edge 400 wide, widening to
  550 wide 500 behind it, then narrowing to a 350 wide rear edge 600 behind the
  front: (u forward, w left) = (0, ±200), (−500, ±275), (−600, ±175).
* T.1.2: 350 × 350 held vertically, 50 × 50 corner chamfers, R50 notches at the
  top and bottom centre, 7 mm thick. Components may pass through the 50 mm
  centre band, so only the two halves outside it must be clear; the notches are
  filled in (a larger template, so a pass is still a pass). Each half is the
  convex hexagon (|y|, z − z₀) = (25, ±175), (125, ±175), (175, ±125).

Readings (recommended; only passes are claimed, otherwise undetermined):

* T.1.1: centred on y = 0, front toward +x. Some fore-aft position x₀ (searched
  on a 10 mm grid) and a final depth z_f no higher than both 25 below the lowest
  point of the upper side impact tubes' top and 320 above the chassis's lowest
  point, such that the template lowered straight down from above to z_f (the
  hexagon at z_f swept upward without limit) meets nothing: no frame tube (as
  its centreline swept by a ball of its radius), no drawn part except the seat
  and steering column (removable, T.1.1.4.a), no drawn point except those on the
  steering wheel (removable).
* T.1.2: centred on y = 0. Lowered from above with its front face at or behind
  x_s, the rearmost of the steering wheel centre and any drawn steering column
  (T.1.2.2.a), then moved in
  straight steps (forward, rising or falling, T.1.2.2.c) until its front face is
  at least 100 behind the pedal box's rear face. Each 7 mm thick half, lowered
  from above at the start and swept over every step (the hull of its two
  positions), meets no frame tube, drawn part (the seat stays, T.1.2.3.d) or
  drawn point other than on the steering wheel (removable, T.1.2.3.b). The
  steering column lies in the free 50 mm centre band or ahead of the start. An
  untrusted grid search proposes the path; the path itself is what is checked.
* Clearance is shown exactly with separating planes.
-/

namespace Chassis

/-! ## Convex regions and obstacles -/

/-- The convex hull of `verts`, swept upward without limit when `up`. `edges` and
`sweeps` are directions used to propose separating planes. -/
structure CRegion where
  verts : List Vec3
  up : Bool
  edges : List Vec3
  sweeps : List Vec3

def ex3 : Vec3 := ⟨1, 0, 0⟩
def ey3 : Vec3 := ⟨0, 1, 0⟩
def ez3 : Vec3 := ⟨0, 0, 1⟩

def negV (v : Vec3) : Vec3 := ⟨-v.x, -v.y, -v.z⟩

/-- Largest of `d` and the list's values. -/
def listMax (d : Rat) : List Rat → Rat
  | [] => d
  | x :: xs => listMax (max d x) xs

/-- Smallest of `d` and the list's values. -/
def listMin (d : Rat) : List Rat → Rat
  | [] => d
  | x :: xs => listMin (min d x) xs

def CRegion.supDot (R : CRegion) (n : Vec3) : Rat :=
  match R.verts with
  | [] => 0
  | v :: vs => listMax (n.dot v) (vs.map n.dot)

/-- A plane with normal `n` can bound the region (the upward sweep must not cross it). -/
def CRegion.planeOK (R : CRegion) (n : Vec3) : Bool := !R.up || decide (n.z ≤ 0)

inductive Obs where
  /-- A straight tube: centreline a–b, radius r. -/
  | ball (name : String) (a b : Vec3) (r : Rat)
  /-- A closed box (a drawn part or point, or a bound on a bent tube piece). -/
  | box (name : String) (lo hi : Vec3)

def Obs.name : Obs → String
  | .ball n _ _ _ => n
  | .box n _ _ => n

def boxMinDot (n lo hi : Vec3) : Rat :=
  min (n.x * lo.x) (n.x * hi.x) + min (n.y * lo.y) (n.y * hi.y) + min (n.z * lo.z) (n.z * hi.z)

/-- The obstacle lies strictly beyond the plane n·p = c. -/
def Obs.beyond (o : Obs) (n : Vec3) (c : Rat) : Bool :=
  match o with
  | .ball _ a b r =>
    let m := min (n.dot a) (n.dot b)
    decide (c < m ∧ r ^ 2 * n.normSq < (m - c) ^ 2)
  | .box _ lo hi => decide (c < boxMinDot n lo hi)

def axes3 : List Vec3 := [ex3, negV ex3, ey3, negV ey3, ez3, negV ez3]

def CRegion.faceCands (R : CRegion) : List Vec3 :=
  R.edges.flatMap fun e => R.sweeps.flatMap fun f => let k := Vec3.cross e f; [k, negV k]

def Obs.cands (R : CRegion) : Obs → List Vec3
  | .ball _ a b _ =>
    (R.edges ++ R.sweeps ++ (if R.up then [ez3] else [])).flatMap fun e =>
      let k := Vec3.cross (b - a) e; [k, negV k]
  | .box _ _ _ => []

def sepBy (R : CRegion) (o : Obs) (n : Vec3) : Bool := R.planeOK n && o.beyond n (R.supDot n)

/-- The region's own candidate planes with their offsets, computed once per region. -/
def CRegion.planes (R : CRegion) : List (Vec3 × Rat) :=
  ((axes3 ++ R.faceCands).filter R.planeOK).map fun n => (n, R.supDot n)

/-- Some plane has the region on one side and the obstacle strictly on the other: first the
region's own planes (offsets `ps`, from `CRegion.planes`), then planes fitted to the obstacle. -/
def clearOfP (R : CRegion) (ps : List (Vec3 × Rat)) (o : Obs) : Bool :=
  ps.any (fun p => o.beyond p.1 p.2) || (o.cands R).any (sepBy R o)

def clearOf (R : CRegion) (o : Obs) : Bool := clearOfP R R.planes o

/-- Axis-aligned bounds of a region's vertices: (lo, hi). -/
def vminmax (vs : List Vec3) : Vec3 × Vec3 :=
  match vs with
  | [] => (Vec3.zero, Vec3.zero)
  | v :: rest =>
    (⟨listMin v.x (rest.map (·.x)), listMin v.y (rest.map (·.y)), listMin v.z (rest.map (·.z))⟩,
     ⟨listMax v.x (rest.map (·.x)), listMax v.y (rest.map (·.y)), listMax v.z (rest.map (·.z))⟩)

/-- Axis-aligned bounds of an obstacle. -/
def Obs.bounds : Obs → Vec3 × Vec3
  | .ball _ a b r =>
    let e := max r (-r)
    (⟨min a.x b.x - e, min a.y b.y - e, min a.z b.z - e⟩, ⟨max a.x b.x + e, max a.y b.y + e, max a.z b.z + e⟩)
  | .box _ lo hi => (lo, hi)

/-- The obstacle's bounds lie strictly outside the region's on some axis (above is open
when the region sweeps upward). -/
def apart (up : Bool) (rb ob : Vec3 × Vec3) : Bool :=
  decide (rb.2.x < ob.1.x) || decide (ob.2.x < rb.1.x) || decide (rb.2.y < ob.1.y) || decide (ob.2.y < rb.1.y) ||
  (!up && decide (rb.2.z < ob.1.z)) || decide (ob.2.z < rb.1.z)

def regionClear (R : CRegion) (obs : List Obs) : Bool :=
  let rb := vminmax R.verts
  match obs.filter (fun o => !apart R.up rb o.bounds) with
  | [] => true
  | near => let ps := R.planes; near.all (clearOfP R ps)

/-! ## Obstacles from the design -/

def floorV (v : Vec3) : Vec3 := ⟨(v.x.floor : Int), (v.y.floor : Int), (v.z.floor : Int)⟩
def ceilV (v : Vec3) : Vec3 := ⟨(v.x.ceil : Int), (v.y.ceil : Int), (v.z.ceil : Int)⟩

/-- Nearest multiple of 1/16. -/
def round16 (q : Rat) : Rat := ((16 * q + 1 / 2).floor : Rat) / 16
def round16V (v : Vec3) : Vec3 := ⟨round16 v.x, round16 v.y, round16 v.z⟩

/-- Exported coordinates carry float noise (denominators up to 10^28), which makes the exact
arithmetic slow. Each tube end moves to the nearest 1/16 mm (at most √3/32 mm) and the radius
grows to the next 1/16 mm plus 1/16 mm, so the rounded tube contains the exact one. -/
def roundBall (n : String) (a b : Vec3) (r : Rat) : Obs :=
  .ball n (round16V a) (round16V b) (((16 * max r (-r)).ceil : Rat) / 16 + 1 / 16)

/-- A straight piece is its exact tube; a bent piece is bounded by a box, rounded outward to
whole mm (bigger, so still sound, and keeps the numbers small). -/
def segObs (d : Design) (m : Member) (s : Segment) : Obs :=
  match s with
  | .line i j => roundBall m.id (d.pos i) (d.pos j) m.r
  | .arc _ _ _ => let b := pieceBallBox d m.id m.r s; .box m.id (floorV b.lo) (ceilV b.hi)

def memberObs (d : Design) : List Obs := d.members.flatMap fun m => m.segments.map (segObs d m)

def partObs (keep : Part → Bool) (d : Design) : List Obs :=
  (d.parts.filter keep).map (fun p => .box p.name (floorV p.min) (ceilV p.max)) ++
    (d.points.filter (·.role != .steeringWheel)).map (fun q => .box q.name (floorV q.at_) (ceilV q.at_))

/-- T.1.1.4.a: the seat and steering column may be removed. -/
def t11Keep (p : Part) : Bool := p.role != .seat && p.role != .steeringColumn

/-- Obstacles: every frame tube, drawn part (`keep`) and drawn point except steering wheel
points (the wheel may be removed for both templates). -/
def t11Obs (d : Design) : List Obs := memberObs d ++ partObs t11Keep d
def t12Obs (d : Design) : List Obs := memberObs d ++ partObs (fun _ => true) d

/-! ## Polygons -/

def cyclicEdges (ps : List Vec3) : List Vec3 :=
  match ps with
  | [] => []
  | p :: _ => (ps.zip (ps.drop 1 ++ [p])).map fun (a, b) => b - a

def interleave : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by simp_wf; omega

/-- lo, lo + h, …, up to hi, tried from the middle outward. -/
def gridFromMid (lo hi h : Rat) : List Rat :=
  let n := ((hi - lo) / h).floor.toNat
  let mid := n / 2
  let up := (List.range (n + 1 - mid)).map (mid + ·)
  let down := (List.range mid).map (fun k => mid - 1 - k)
  (interleave up down).map fun i => lo + h * ((i : Nat) : Rat)

/-! ## T.1.1 -/

def t11Poly (x0 z : Rat) : List Vec3 :=
  [⟨x0, 200, z⟩, ⟨x0 - 500, 275, z⟩, ⟨x0 - 600, 175, z⟩, ⟨x0 - 600, -175, z⟩, ⟨x0 - 500, -275, z⟩,
   ⟨x0, -200, z⟩]

def t11Region (x0 zf : Rat) : CRegion :=
  { verts := t11Poly x0 zf, up := true, edges := cyclicEdges (t11Poly x0 zf), sweeps := [ez3] }

/-- Required depth (rational, at or below the real one) and the x₀ search range. -/
def t11Setup (d : Design) : Option (Rat × Rat × Rat) :=
  let ups := d.withRole .sideImpactUpper
  if ups.isEmpty || (structural d).isEmpty then none
  else match sis? d with
    | some s =>
      -- rounded down to a whole mm: deeper is stricter, and keeps the numbers small
      let zf : Rat := ((min ((topEdgeMinI d ups).lo - 25) ((bottomI d (structural d)).lo + 320)).floor : Int)
      some (zf, s.xlo, s.xhi + 600)
    | none => none

/-- First obstacle not shown clear of the region, if any. -/
def firstBlocker (R : CRegion) (obs : List Obs) : Option Obs :=
  let rb := vminmax R.verts
  match obs.filter (fun o => !apart R.up rb o.bounds) with
  | [] => none
  | near => let ps := R.planes; near.find? fun o => !clearOfP R ps o

/-- Search (not trusted): tries each position, testing the last blocker first. -/
def t11Search (obs : List Obs) (zf : Rat) (xs : List Rat) : Option Rat := Id.run do
  let mut hint : List Obs := []
  for x0 in xs do
    match firstBlocker (t11Region x0 zf) (hint ++ obs) with
    | none => return some x0
    | some b => hint := [b]
  return none

def t11Find (d : Design) : Option Rat :=
  match t11Setup d with
  | some (zf, lo, hi) =>
    match t11Search (t11Obs d) zf (gridFromMid lo hi 10) with
    | some x0 => if regionClear (t11Region x0 zf) (t11Obs d) then some x0 else none
    | none => none
  | none => none

def blockers (R : CRegion) (obs : List Obs) : List String :=
  let rb := vminmax R.verts
  let near := obs.filter (fun o => !apart R.up rb o.bounds)
  let ps := R.planes
  ((near.filter fun o => !clearOfP R ps o).map Obs.name).eraseDups

def T_1_1 : CheckEntry where
  id := "T.1.1"
  statement := "the T.1.1 template (centred, horizontal) lowered straight down at some fore-aft position to a " ++
    "depth at least 25 mm below the lowest point of the upper side impact tubes' top and at most 320 mm above " ++
    "the chassis's lowest point meets no frame tube, drawn part (except the seat and steering column) or " ++
    "drawn point (except on the steering wheel); only passes are claimed"
  decide d := if (t11Find d).isSome then .yes else .unknown
  explain d := match t11Setup d with
    | none => [{ subject := "cockpit opening", verdict := .unknown,
                 detail := "needs straight upper and lower side impact tubes and structural members" }]
    | some (zf, lo, hi) =>
      match t11Find d with
      | some x0 =>
        [{ subject := "cockpit opening", verdict := .yes,
           detail := s!"template front edge at x = {fmt3 x0}, lowered to z = {fmt3 zf}: nothing in the way" }]
      | none =>
        let n := ((hi - lo) / 100).floor.toNat
        let tries := ((List.range (n + 1)).map fun (i : Nat) => lo + 100 * ((i : Nat) : Rat)).map fun x0 =>
          (x0, blockers (t11Region x0 zf) (t11Obs d))
        let best := tries.foldl (fun b t => if t.2.length < b.2.length then t else b) ((tries.headD (lo, [])))
        [{ subject := "cockpit opening", verdict := .unknown,
           detail := s!"no position on x {fmt3 lo}..{fmt3 hi} passes down to z = {fmt3 zf}; " ++
             "of positions every 100 mm, the fewest blockers " ++
             s!"are at front edge x = {fmt3 best.1}: " ++ ", ".intercalate best.2 }]

/-! ## T.1.2 -/

def t12Half (s : Rat) (x z0 : Rat) : List Vec3 :=
  [⟨x, s * 25, z0 + 175⟩, ⟨x, s * 125, z0 + 175⟩, ⟨x, s * 175, z0 + 125⟩, ⟨x, s * 175, z0 - 125⟩,
   ⟨x, s * 125, z0 - 175⟩, ⟨x, s * 25, z0 - 175⟩]

/-- The 7 mm thick half `s` (±1) with its front face at x and centre height z. -/
def t12Slab (s : Rat) (p : Rat × Rat) : List Vec3 := t12Half s (p.1 - 7) p.2 ++ t12Half s p.1 p.2

/-- Half `s` lowered from above to position `p`. -/
def t12Insert (s : Rat) (p : Rat × Rat) : CRegion :=
  { verts := t12Slab s p, up := true, edges := cyclicEdges (t12Half s p.1 p.2) ++ [ex3], sweeps := [ex3, ez3] }

/-- Half `s` moved in a straight line from `p` to `q` (the hull of both positions). -/
def t12Move (s : Rat) (p q : Rat × Rat) : CRegion :=
  let dir : Vec3 := ⟨q.1 - p.1, 0, q.2 - p.2⟩
  { verts := t12Slab s p ++ t12Slab s q, up := false,
    edges := cyclicEdges (t12Half s p.1 p.2) ++ [ex3, dir], sweeps := [ex3, dir] }

def bothClear (obs : List Obs) (f : Rat → CRegion) : Bool := regionClear (f 1) obs && regionClear (f (-1)) obs

def movesClear (obs : List Obs) : List (Rat × Rat) → Bool
  | p :: q :: rest => bothClear obs (fun s => t12Move s p q) && movesClear obs (q :: rest)
  | _ => true

/-- A certificate: positions (front-face x, centre z), starting at or behind the column's
rear end, inserted from above, moved straight between consecutive positions, ending at
or beyond 100 behind the pedals. -/
def t12PathOK (obs : List Obs) (xs xe : Rat) (path : List (Rat × Rat)) : Bool :=
  match path with
  | [] => false
  | p0 :: rest =>
    decide (p0.1 ≤ xs) && bothClear obs (fun s => t12Insert s p0) && movesClear obs (p0 :: rest) &&
      decide (xe ≤ ((p0 :: rest).getLast (by simp)).1)

/-- Insertion x (the rearmost of the steering wheel centre and any drawn steering column),
end x (100 behind the pedal box's rear face), lowest z. -/
def t12Setup (d : Design) : Option (Rat × Rat × Rat) :=
  match d.steeringWheel, d.part? .pedalBox with
  | some sw, some pb =>
    let xs := listMin sw.center.x ((partsWith d .steeringColumn).map (·.min.x))
    if xs ≤ pb.min.x - 100 ∧ ¬ (structural d).isEmpty then
      some (xs, pb.min.x - 100, (((bottomI d (structural d)).lo).floor : Int))
    else none
  | _, _ => none

/-- Obstacles that can meet a template between x = lo and x = hi (others are clear of it
by a plane normal to x, so dropping them only speeds up the search; the certificate is
re-checked against every obstacle). -/
def obsBetween (obs : List Obs) (lo hi : Rat) : List Obs :=
  obs.filter fun o => match o with
    | .ball _ a b r => decide (min a.x b.x - max r (-r) ≤ hi ∧ lo ≤ max a.x b.x + max r (-r))
    | .box _ l h => decide (l.x ≤ hi ∧ lo ≤ h.x)

/-- Neighbouring height indices, nearest first, within `step` of `k`. -/
def nearOrder (k nz step : Nat) : List Nat :=
  (k :: (List.range step).flatMap fun i =>
    if i + 1 ≤ k then [k + (i + 1), k - (i + 1)] else [k + (i + 1)]).filter (· ≤ nz)

/-- Depth-first search (not trusted) over stations every 20 mm and heights every 10 mm,
moving at most 20 mm up or down per station; `dead` remembers states with no way on. -/
partial def t12Dfs (obs : List Obs) (xAt : Nat → Rat) (zAt : Nat → Rat) (nx nz : Nat)
    (j k : Nat) (dead : Array Bool) : Option (List (Rat × Rat)) × Array Bool := Id.run do
  let here := (xAt j, zAt k)
  if j ≥ nx then return (some [here], dead)
  let idx := j * (nz + 1) + k
  if dead.getD idx false then return (none, dead)
  let near := obsBetween obs (xAt j - 7) (xAt (j + 1))
  let mut dd := dead
  for k' in nearOrder k nz 2 do
    let there := (xAt (j + 1), zAt k')
    if !dd.getD ((j + 1) * (nz + 1) + k') false && bothClear near (fun s => t12Move s here there) then
      let (r, d2) := t12Dfs obs xAt zAt nx nz (j + 1) k' dd
      dd := d2
      if let some path := r then return (some (here :: path), dd)
  return (none, dd.set! idx true)

def t12Search (obs : List Obs) (xs xe zb : Rat) : Option (List (Rat × Rat)) := Id.run do
  let nz := 60
  let zAt (k : Nat) : Rat := zb + 175 + 10 * (k : Rat)
  let nx := ((xe - xs) / 20).ceil.toNat
  let xAt (j : Nat) : Rat := if j ≥ nx then xe else xs + 20 * (j : Rat)
  let ins := obsBetween obs (xs - 7) xs
  -- prune: a state is worth visiting only if the slab fits there and some chain of
  -- fitting slabs (heights changing by at most 2 steps) reaches the end
  let free (j k : Nat) : Bool :=
    let x := xAt j
    let near := obsBetween obs (x - 7) x
    bothClear near fun s =>
      { verts := t12Slab s (x, zAt k), up := false, edges := cyclicEdges (t12Half s x (zAt k)) ++ [ex3],
        sweeps := [ex3] }
  let mut dead : Array Bool := Array.replicate ((nx + 1) * (nz + 1)) true
  for i in [0:nx + 1] do
    let j := nx - i
    for k in [0:nz + 1] do
      let onward := j == nx || (nearOrder k nz 2).any fun k' => !dead.getD ((j + 1) * (nz + 1) + k') true
      if onward && free j k then dead := dead.set! (j * (nz + 1) + k) false
  for k in (gridFromMid 0 (nz : Rat) 1).map (fun z => z.floor.toNat) do
    if bothClear ins (fun s => t12Insert s (xs, zAt k)) then
      let (r, d2) := t12Dfs obs xAt zAt nx nz 0 k dead
      dead := d2
      if r.isSome then return r
  return none

def t12Find (d : Design) : Option (List (Rat × Rat)) :=
  match t12Setup d with
  | some (xs, xe, zb) =>
    match t12Search (t12Obs d) xs xe zb with
    | some path => if t12PathOK (t12Obs d) xs xe path then some path else none
    | none => none
  | none => none

def pathStr (path : List (Rat × Rat)) : String :=
  " → ".intercalate (path.map fun p => s!"({fmt3 p.1}, {fmt3 p.2})")

def T_1_2 : CheckEntry where
  id := "T.1.2"
  statement := "the T.1.2 template (centred, vertical, 7 mm thick, centre band free) lowered from above with its " ++
    "front face at or behind the steering wheel centre and any drawn steering column, then moved forward " ++
    "(rising or falling as needed) until its front face is 100 mm behind the pedal box's rear face, meets no " ++
    "frame tube, drawn part (the seat stays) or drawn point (except on the steering wheel); only passes are claimed"
  decide d := if (t12Find d).isSome then .yes else .unknown
  explain d := match t12Setup d with
    | none => [{ subject := "cockpit cross section", verdict := .unknown,
                 detail := "needs the steering wheel, a pedalBox part ahead of it, and structural members" }]
    | some (xs, xe, zb) =>
      match t12Find d with
      | some path =>
        [{ subject := "cockpit cross section", verdict := .yes,
           detail := s!"passes along (front face x, centre z): {pathStr path}" }]
      | none =>
        let obs := t12Obs d
        let tries := ((List.range 13).map fun (i : Nat) => zb + 175 + 50 * ((i : Nat) : Rat)).map fun z0 =>
          (z0, (([t12Insert 1 (xs, z0), t12Insert (-1) (xs, z0), t12Move 1 (xs, z0) (xe, z0),
                  t12Move (-1) (xs, z0) (xe, z0)]).flatMap fun R => blockers R obs).eraseDups)
        let best := tries.foldl (fun b t => if t.2.length < b.2.length then t else b) (tries.headD (zb, []))
        [{ subject := "cockpit cross section", verdict := .unknown,
           detail := s!"no path found from x = {fmt3 xs} to {fmt3 xe} (heights every 10 mm, moving at most 20 mm per 20 mm); " ++
             s!"at one height the fewest blockers are at centre z = {fmt3 best.1}: " ++ ", ".intercalate best.2 }]

end Chassis
