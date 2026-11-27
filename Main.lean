import Chassis

/-!
`chassis-parse FILE [--canonical]`

Reads a `design.json`, checks it, and prints either a one-line summary or, with
`--canonical`, the parsed design with exact rational numbers.

Exit codes: 0 valid, 1 invalid design (problems on stderr, one per line),
2 usage or file error.
-/

open Chassis

def summary (d : Design) : String :=
  let segs := d.members.foldl (fun n m => n + m.segments.length) 0
  let arcs := d.members.foldl (fun n m =>
    n + (m.segments.filter (fun s => match s with | .arc .. => true | _ => false)).length) 0
  s!"OK: {d.nodes.length} nodes, {d.members.length} members ({segs} segments, {arcs} arcs), " ++
  s!"{d.wheels.length} wheels, steering wheel: {if d.steeringWheel.isSome then "yes" else "no"}, " ++
  s!"{d.certificates.length} certificates, driver template: {if d.driverTemplate.isSome then "yes" else "no"}"

def usage : String := "usage: chassis-parse FILE [--canonical]"

def main (args : List String) : IO UInt32 := do
  let (path, canonical) ← match args with
    | [p] => pure (p, false)
    | [p, "--canonical"] => pure (p, true)
    | _ => do IO.eprintln usage; return 2
  let text ← try IO.FS.readFile path catch e => do
    IO.eprintln s!"error: cannot read {path}: {e}"
    return 2
  match Parse.parseText text with
  | .error errs =>
    for e in errs do IO.eprintln s!"error: {e}"
    IO.eprintln s!"{errs.length} problem(s); design rejected"
    return 1
  | .ok vd =>
    if canonical then IO.println (Canonical.design vd.1).compress
    else IO.println (summary vd.1)
    return 0
