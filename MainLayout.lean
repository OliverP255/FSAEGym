import Chassis
import Chassis.Layout

/-!
`layout-check FILE [--json] [--all] [--strict]`

Parses a car layout (`layout.json`, format `fsae-car-layout`) and reports the
rules that can be checked before the frame exists (`Chassis.layoutChecks`),
then the rules that wait for the frame (shown with `--all`).

`--strict` does not apply input assumption A-PLATE-ON-BULKHEAD, so F.8.5.7.a is
undetermined.

Exit codes: 0 no rule fails, 1 at least one "must" rule fails, 2 usage or file
error, 3 the layout was rejected by the parser.
-/

open Chassis

def usage : String := "usage: layout-check FILE [--json] [--all] [--strict]"

def main (args : List String) : IO UInt32 := do
  let json := args.contains "--json"
  let all := args.contains "--all"
  let strict := args.contains "--strict"
  let known := ["--json", "--all", "--strict"]
  if let some bad := args.find? (fun a => a.startsWith "--" && !known.contains a) then
    IO.eprintln s!"unknown option {bad}"; IO.eprintln usage; return 2
  let files := args.filter (fun a => !a.startsWith "--")
  let [path] := files | do IO.eprintln usage; return 2
  let text ← try IO.FS.readFile path catch e => do
    IO.eprintln s!"error: cannot read {path}: {e}"; return 2
  match Layout.parseText text with
  | .error errs =>
    for e in errs do IO.eprintln s!"error: {e}"
    IO.eprintln s!"{errs.length} problem(s); layout rejected before any rule was checked"
    return 3
  | .ok d =>
    let run := evaluateLayout d strict
    if json then IO.println (renderJson run).compress
    else IO.println (renderText run all)
    return (if run.rules.any (·.status == .fail) then 1 else 0)
