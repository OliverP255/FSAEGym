import Chassis

/-! Compile-time tests: `lake build ChassisTest` fails if any `#guard` fails. -/

open Chassis

-- ids
#guard validId "MH" && validId "FBS_U-L.2" && validId (String.ofList (List.replicate 64 'a'))
#guard !validId "" && !validId "a b" && !validId "Ñ" && !validId (String.ofList (List.replicate 65 'a'))
#guard validRuleId "F.8.8.2.a" && validRuleId "IN.11.2.1" && validRuleId "T.1.1"
#guard !validRuleId "F" && !validRuleId "F.8.8.2.ab" && !validRuleId "f.1" && !validRuleId "ABC.1"
#guard !validRuleId "F..1" && !validRuleId "F.1." && !validRuleId "F.a.1" && !validRuleId "F.1.A"

-- enums round-trip (also proved in Design.lean)
#guard Role.all.all (fun r => Role.ofString? r.toString == some r)
#guard Role.all.length == 19
#guard Role.ofString? "MainHoop" == none

-- exact geometry
#guard circumcentre ⟨0, 0, 0⟩ ⟨2, 0, 0⟩ ⟨0, 2, 0⟩ == ⟨1, 1, 0⟩
#guard circumcentre ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ == ⟨1/3, 1/3, 1/3⟩

def nodesOf (ps : List (String × Vec3)) : List Node := ps.map fun (i, p) => ⟨i, p⟩

def tube (segs : List Segment) : Member :=
  { id := "T", role := .structural, material := .steel, profile := ⟨.round, 254/10, 165/100⟩,
    segments := segs, sourceIds := [] }

def designOf (ps : List (String × Vec3)) (ms : List Member) : Design :=
  { source := ⟨"", "", "", ""⟩, vehicle := ⟨.IC, .tubeFrame⟩, nodes := nodesOf ps, members := ms,
    steeringWheel := none, wheels := [], certificates := [] }

-- A quarter-circle fillet between a line along +x and a line along +y (centre (1000, 100)).
def fillet (via : Vec3) : Design :=
  designOf [("A", ⟨0, 0, 0⟩), ("T1", ⟨1000, 0, 0⟩), ("T2", ⟨1100, 100, 0⟩), ("B", ⟨1100, 1000, 0⟩)]
    [tube [.line 0 1, .arc 1 via 2, .line 2 3]]

#guard decide (fillet ⟨1060, 20, 0⟩).WellFormed            -- via on the short arc
#guard !decide (fillet ⟨940, 180, 0⟩).WellFormed           -- via on the long way round
#guard (diagnose (fillet ⟨940, 180, 0⟩)).length == 2       -- kinks at both joints

def kinked (cy : Rat) : Design :=
  designOf [("A", ⟨0, 0, 0⟩), ("B", ⟨1000, 0, 0⟩), ("C", ⟨2000, cy, 0⟩)] [tube [.line 0 1, .line 1 2]]

#guard decide (kinked 1).WellFormed             -- sin θ just under 0.001
#guard !decide (kinked (1001/1000)).WellFormed  -- just over
#guard decide (kinked (-1)).WellFormed

-- the gate and the messages agree (here by evaluation; `diagnose_eq_nil_iff` proves it in general)
#guard (diagnose (kinked 2)).isEmpty == decide (kinked 2).WellFormed

-- strict pre-scan
#guard (StrictJson.scan "{\"a\": 1, \"b\": {\"a\": 2}}").toBool
#guard !(StrictJson.scan "{\"a\": 1, \"a\": 2}").toBool
#guard !(StrictJson.scan "{\"\\u0061\": 1}").toBool
#guard (StrictJson.scan "{\"x\": \"\\u0061\"}").toBool        -- escapes in values are fine
#guard !(StrictJson.scan "[1e401]").toBool && (StrictJson.scan "[1e400]").toBool
#guard !(StrictJson.scan ("[" ++ String.ofList (List.replicate 60 '1') ++ "1]")).toBool
#guard (StrictJson.scan "[\"{\\\"a\\\":1,\\\"a\\\":2}\"]").toBool -- braces inside strings are text

-- whole pipeline
def minimal : String :=
  "{\"format\":\"fsae-chassis-design\",\"formatVersion\":1,\"units\":{\"length\":\"mm\"}," ++
  "\"source\":{\"tool\":\"t\",\"document\":\"\",\"exporter\":\"e\",\"exportedAt\":\"\"}," ++
  "\"vehicle\":{\"powertrain\":\"EV\",\"construction\":\"tubeFrame\"}," ++
  "\"nodes\":[{\"id\":\"A\",\"x\":0,\"y\":0,\"z\":0},{\"id\":\"B\",\"x\":25.4,\"y\":1e-3,\"z\":-0.0}]," ++
  "\"members\":[{\"id\":\"M\",\"role\":\"mainHoop\",\"material\":\"steel\"," ++
  "\"section\":{\"shape\":\"round\",\"od\":25.4,\"wall\":2.4}," ++
  "\"segments\":[{\"kind\":\"line\",\"from\":\"A\",\"to\":\"B\"}]}]}"

#guard match Parse.parseText minimal with
  | .ok vd => vd.1.nodes[1]?.map (·.pos) == some ⟨127/5, 1/1000, 0⟩ && vd.1.vehicle.powertrain == .EV
  | .error _ => false

#guard match Parse.parseText (minimal.replace "\"mm\"" "\"cm\"") with
  | .error [e] => e.startsWith "$.units.length: must be \"mm\""
  | _ => false

#guard match Parse.parseText (minimal.replace "\"od\":25.4" "\"od\":2.54") with
  | .error [e] => e.startsWith "members[0] (\"M\").section"
  | _ => false

-- invariants are usable as facts downstream
example (vd : ValidDesign) : ∀ m ∈ vd.1.members, ∀ s ∈ m.segments, s.start < vd.1.nodes.length :=
  fun _ hm _ hs => vd.2.segment_start_lt hm hs
