import Chassis
import Chassis.Report

/-!
`chassis-check FILE [--json] [--all]`

Parses a design.json and reports every rule in F.3, F.5, F.6 and V.1.

Exit codes: 0 no rule fails, 1 at least one "must" rule fails, 2 usage or file
error, 3 the design was rejected by the parser (not well-formed).
-/

open Chassis

def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let all := args.contains "--all"
  let files := args.filter (fun a => !a.startsWith "--")
  let some path := files.head? | do
    IO.eprintln "usage: chassis-check FILE [--json] [--all]"; return 2
  if files.length != 1 then
    IO.eprintln "usage: chassis-check FILE [--json] [--all]"; return 2
  let text ← try IO.FS.readFile path catch e => do
    IO.eprintln s!"error: cannot read {path}: {e}"; return 2
  match Parse.parseText text with
  | .error errs =>
    for e in errs do IO.eprintln s!"error: {e}"
    IO.eprintln s!"{errs.length} problem(s); design rejected before any rule was checked"
    return 3
  | .ok vd =>
    let rs := evaluate vd.1
    if json then IO.println (renderJson rs).compress
    else IO.println (renderText rs all)
    return (if rs.any (·.status == .fail) then 1 else 0)
