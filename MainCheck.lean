import Chassis
import Chassis.Report

/-!
`chassis-check FILE [--json] [--all] [--strict]`

Parses a design.json and reports every rule in F.3, F.5, F.6 and V.1.

`--strict` checks the design exactly as exported, without input assumption
A-LATERAL-PLANE (see `Chassis/Idealise.lean`).

Exit codes: 0 no rule fails, 1 at least one "must" rule fails, 2 usage or file
error, 3 the design was rejected by the parser (not well-formed).
-/

open Chassis

def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let all := args.contains "--all"
  let strict := args.contains "--strict"
  let known := ["--json", "--all", "--strict"]
  if let some bad := args.find? (fun a => a.startsWith "--" && !known.contains a) then
    IO.eprintln s!"unknown option {bad}"
    IO.eprintln "usage: chassis-check FILE [--json] [--all] [--strict]"; return 2
  let files := args.filter (fun a => !a.startsWith "--")
  let some path := files.head? | do
    IO.eprintln "usage: chassis-check FILE [--json] [--all] [--strict]"; return 2
  if files.length != 1 then
    IO.eprintln "usage: chassis-check FILE [--json] [--all] [--strict]"; return 2
  let text ← try IO.FS.readFile path catch e => do
    IO.eprintln s!"error: cannot read {path}: {e}"; return 2
  match Parse.parseText text with
  | .error errs =>
    for e in errs do IO.eprintln s!"error: {e}"
    IO.eprintln s!"{errs.length} problem(s); design rejected before any rule was checked"
    return 3
  | .ok vd =>
    let run := evaluateRun vd.1 strict
    if json then IO.println (renderJson run).compress
    else IO.println (renderText run all)
    return (if run.rules.any (·.status == .fail) then 1 else 0)
