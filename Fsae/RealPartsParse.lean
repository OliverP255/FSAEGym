import Fsae.Layout
import Fsae.RealParts

/-!
# `parts.json` (format `fsae-car-parts`, version 1)

Strict like the other parsers: unknown keys, missing keys and unknown words are errors. What cannot be checked, and is trusted, is
that the solid is inside the extent and the union of the cover, that the filled boxes are inside the solid, and that the points are on it.
What can be checked is that these agree with each other: a disagreement usually means a wrong unit, axis or placement.
-/

open Lean

namespace Fsae.Layout

open Fsae.Parse

def geometries : List (String × PartSource) :=
  [("makerCad", .makerCad), ("communityCad", .communityCad), ("teamCad", .teamCad), ("simplified", .simplified)]
def fits : List (String × PartMatch) := [("exact", .exact), ("standIn", .standIn), ("simplified", .simplified)]

/-- Roles a part without a layout box may have. A part of any other role is one the rules look for by its box. -/
def extraRoles : List PartRole := [.other, .nonCrushable, .exhaust, .engine, .coolant, .fuelSystem, .brakeMasterCylinder,
  .brakeReservoir, .lowVoltageBattery]

def parseBox (path : String) (j : Json) : M Box := do
  let kvs ← fields path j
  expectKeys path kvs ["min", "max"]
  let b : Box := ⟨"", ← field path kvs "min" parseVec, ← field path kvs "max" parseVec⟩
  unless b.nonempty do throw s!"{path}: min must be ≤ max in x, y and z"
  return b

def cutTo (e b : Box) : Box := ⟨b.name, ⟨max b.lo.x e.lo.x, max b.lo.y e.lo.y, max b.lo.z e.lo.z⟩,
  ⟨min b.hi.x e.hi.x, min b.hi.y e.hi.y, min b.hi.z e.hi.z⟩⟩

def parsePosition (path : String) (j : Json) : M WheelPosition := do
  let s ← asString path j
  match WheelPosition.ofString? s with
  | some p => return p
  | none => throw s!"{path}: unknown wheel {quote s} (expected FL, FR, RL, RR)"

def listAt (path : String) (kvs : List (String × Json)) (k : String) (f : String → Json → M α) : M (List α) := do
  match kvs.lookup k with
  | none => pure []
  | some j => do
    let xs ← arr s!"{path}.{k}" j
    ((List.range xs.length).zip xs).mapM fun (i, x) => f s!"{path}.{k}[{i}]" x

/-- A closed hole: `box`, and `by`, the name of the part in it. -/
def parseSealed (path : String) (j : Json) : M Sealed := do
  let kvs ← fields path j
  expectKeys path kvs ["box", "by"]
  return { filler := ← field path kvs "by" asString, box := ← field path kvs "box" parseBox }

/-- `moves`: `body` (one pivot, or two on the axis the part swings about), `wheel`, `steers`, and `rack` for a tie rod. -/
def parseMoves (path : String) (j : Json) : M Moves := do
  let kvs ← fields path j
  expectKeys path kvs ["body", "wheel", "steers"] ["rack"]
  let body ← listAt path kvs "body" parseVec
  let v : Moves := { body, wheel := ← field path kvs "wheel" parseVec, steers := (← optBool path kvs "steers").getD false,
                     rack := (← optBool path kvs "rack").getD false }
  unless body.length = 1 || body.length = 2 do throw s!"{path}.body: needs one pivot, or two on the axis the part swings about"
  if v.rack && (!v.steers || body.length ≠ 1) then throw s!"{path}.rack: a tie rod has one pivot on the rack and its other end steers"
  if (linkMotion v.body v.wheel v.wheel v.rack).isNone then
    throw s!"{path}: the pivots on the car are one point, or the end at the wheel is on their axis"
  return v

def optWheel (path : String) (kvs : List (String × Json)) (k : String) : M (Option WheelPosition) := do
  match kvs.lookup k with
  | none => pure none
  | some j => some <$> parsePosition s!"{path}.{k}" j

def parseRealPart (d : Design) (name : String) (j : Json) : M RealPart := do
  let path := s!"$.parts[{quote name}]"
  let kvs ← fields path j
  expectKeys path kvs ["geometry", "match", "coverToleranceMm", "extent", "cover", "points"]
    ["wheel", "body", "tyre", "role", "material", "filled", "sealed", "rim", "moves", "note"]
  if let some n := kvs.lookup "note" then discard <| asString s!"{path}.note" n
  let wheel ← optWheel path kvs "wheel"
  let tyre ← optWheel path kvs "tyre"
  let body := (← optBool path kvs "body").getD false
  let rim := (← optBool path kvs "rim").getD false
  if rim && (wheel.isNone || body) then throw s!"{path}.rim: only a part with wheel, and without body, may have it"
  let moves ← match kvs.lookup "moves" with
    | none => pure none
    | some m => some <$> parseMoves s!"{path}.moves" m
  if moves.isSome && !(wheel.isSome && body) then throw s!"{path}.moves: only a part with both wheel and body may have it"
  let drawn := d.parts.any (·.name == name)
  let extra := wheel.isSome || body
  let steering := match kvs.lookup "role" with | some (.str "steeringWheel") => true | _ => false
  let role ← if steering then pure (some .other) else optEnum path kvs "role" "role" partRoles
  let material ← optEnum path kvs "material" "material" materials
  if drawn && (extra || tyre.isSome) then throw s!"{path}: the layout has a box of this name, so wheel, body and tyre are not allowed"
  if extra && tyre.isSome then throw s!"{path}: give tyre, or wheel and body, not both"
  if !drawn && !extra && tyre.isNone then
    throw s!"{path}: no box in the layout has this name, and none of wheel, body and tyre is given"
  if !extra && (role.isSome || material.isSome) then throw s!"{path}: role and material are the layout box's; give them there"
  if (d.parts.any fun p => p.name == name && p.role == .jackingPoint) then
    throw s!"{path}: a jackingPoint box marks a frame tube and has no real part"
  if let some r := role then
    unless extraRoles.contains r do throw s!"{path}.role: draw a part with this role as a box in the layout"
  let tol ← field path kvs "coverToleranceMm" asRat
  unless decide (0 ≤ tol ∧ tol ≤ 5) do throw s!"{path}.coverToleranceMm: must be from 0 to 5"
  let extent ← field path kvs "extent" parseBox
  unless inBounds extent.lo && inBounds extent.hi do throw s!"{path}.extent: outside ±10000 mm"
  let named (b : Box) : Box := { b with name }
  let cover := ((← listAt path kvs "cover" parseBox).map (cutTo extent)).filter (·.nonempty)
  let points ← listAt path kvs "points" parseVec
  let filled ← listAt path kvs "filled" parseBox
  let holes ← listAt path kvs "sealed" parseSealed
  if !holes.isEmpty && !(d.parts.any fun p => p.name == name && [PartRole.firewall, .floorCloseout].contains p.role) then
    throw s!"{path}.sealed: only a firewall or floorCloseout box may have it"
  if let some h := holes.find? (!boxInside onTol ·.box extent) then
    throw s!"{path}.sealed: the box from {vecStr h.box.lo} to {vecStr h.box.hi} is not inside the extent"
  if holes.length > 100 then throw s!"{path}.sealed: at most 100 holes"
  if cover.isEmpty then throw s!"{path}.cover: needs at least one box that meets the extent"
  if points.isEmpty then throw s!"{path}.points: needs at least one point"
  if cover.length > 5000 || points.length > 5000 || filled.length > 5000 then throw s!"{path}: at most 5000 boxes and points each"
  if let some b := filled.find? (!boxInside onTol · extent) then
    throw s!"{path}.filled: the box from {vecStr b.lo} to {vecStr b.hi} is not inside the extent"
  if let some v := points.find? fun v => !boxInside onTol (pointBox "" v) extent then
    throw s!"{path}.points: {vecStr v} is not inside the extent"
  let boxes := cover.toArray
  let index := coverIndex boxes
  if let some v := points.find? fun v => !inCover onTol cover boxes index v then
    throw s!"{path}.points: {vecStr v} is in no cover box, so the cover does not contain the part"
  unless boxInside tol extent (pointsHull points) do
    throw s!"{path}.points: they must come within coverToleranceMm of all six faces of the extent"
  return { name, wheel, body, rim, moves, tyre, steering, role := role.getD .other, material,
           geometry := ← field path kvs "geometry" (asEnum · "geometry" (enumOf geometries) (geometries.map (·.1))),
           fit := ← field path kvs "match" (asEnum · "match" (enumOf fits) (fits.map (·.1))),
           tol, extent := named extent, cover := joinBoxes (cover.map named), points, filled := joinBoxes (filled.map named),
           sealedHoles := holes.map fun h => ({ h with box := named h.box }, false) }

def parsePartsJson (d : Design) (j : Json) : M (List RealPart) := do
  let kvs ← fields "$" j
  expectKeys "$" kvs ["format", "formatVersion", "units", "parts"] ["source", "notes"]
  unless (← field "$" kvs "format" asString) == "fsae-car-parts" do throw "$.format: expected \"fsae-car-parts\""
  unless (← field "$" kvs "formatVersion" (asRat ·)) == 1 do throw "$.formatVersion: this checker reads version 1"
  unless (← field "$" kvs "units" asString) == "mm" do throw "$.units: must be \"mm\""
  let R ← (← fields "$.parts" (← get "$" kvs "parts")).mapM fun (k, pj) => parseRealPart d k pj
  for r in R do
    if let some h := r.sealedHoles.find? fun h => h.1.filler == r.name || !R.any (·.name == h.1.filler) then
      throw s!"$.parts[{quote r.name}].sealed: by {quote h.1.filler} must be the name of another entry"
  return (closeHoles R).map fun r =>
    if d.parts.any fun p => p.name == r.name && [PartRole.firewall, .floorCloseout].contains p.role then growPanel r else r

/-- Read `parts.json` against the layout it describes. Every problem part is named. -/
def parsePartsText (d : Design) (text : String) : Except (List String) (List RealPart) := do
  match StrictJson.scan text with
  | .error e => throw [e]
  | .ok () => pure ()
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => throw [s!"invalid JSON: {e}"]
  match parsePartsJson d j with
  | .ok r => pure r
  | .error e => throw [e]

end Fsae.Layout
