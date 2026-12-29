import Fsae
import Fsae.Layout
import Fsae.RealPartsParse

/-!
`layout-check FILE [--frame DESIGN] [--suspension SUSP] [--circuit CIRCUIT] [--parts PARTS] [--json] [--all] [--strict]`

Parses a car layout (`layout.json`, format `fsae-car-layout`) and reports the
rules that can be checked before the frame exists (`Fsae.layoutChecks`),
then the rules that wait for the frame (shown with `--all`).

`--frame DESIGN` adds a frame `design.json` (format `fsae-chassis-design`): its
tubes join the layout's wheels, template, parts and points, and the rules that
need both are checked too (`layoutFrameChecks`). The layout's wheels and driver
template are used; the frame's own are ignored.

`--suspension SUSP` adds chain and wheel-travel data from `suspension.json`.

`--circuit CIRCUIT` adds the low voltage circuit (`fsae-lv-circuit`) for the
Shutdown Circuit rules (IC.9, T.3.3, T.9.4).

`--parts PARTS` reads the real parts (`parts.json`, format `fsae-car-parts`): the rules that read boxes are then decided on
the parts' own bounds (`Fsae/RealParts.lean`), and rows PARTS.1 to PARTS.3 say how the parts fit their boxes.

`--strict` applies no input assumption: A-PLATE-ON-BULKHEAD (F.8.5.7.a is then
undetermined without a bulkhead) and, with a frame, A-FRONT-PLANE and
A-LATERAL-PLANE.

Exit codes: 0 no rule fails, 1 at least one "must" rule fails, 2 usage or file
error, 3 the layout was rejected by the parser.
-/

open Fsae

def usage : String :=
  "usage: layout-check FILE [--frame DESIGN] [--suspension SUSP] [--circuit CIRCUIT] [--parts PARTS] [--json] [--all] [--strict]"

/-- Split `--KEY PATH` out of the arguments. -/
def takeOpt (key : String) : List String → Option String × List String
  | a :: p :: rest =>
    if a == key then let (_, r) := takeOpt key rest; (some p, r)
    else let (v, r) := takeOpt key (p :: rest); (v, a :: r)
  | other => (none, other)

def main (args0 : List String) : IO UInt32 := do
  if args0.getLast? == some "--frame" || args0.getLast? == some "--suspension" || args0.getLast? == some "--circuit" ||
      args0.getLast? == some "--parts" then
    do IO.eprintln usage; return 2
  let (framePath, args1) := takeOpt "--frame" args0
  let (suspPath, args2) := takeOpt "--suspension" args1
  let (circPath, args3) := takeOpt "--circuit" args2
  let (partsPath, args) := takeOpt "--parts" args3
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
  | .ok lay =>
    let lay ← match suspPath with
      | none => pure lay
      | some sp => do
        let stext ← try IO.FS.readFile sp catch e => do
          IO.eprintln s!"error: cannot read {sp}: {e}"; return 2
        match Layout.parseSuspensionText stext with
        | .error errs =>
          for e in errs do IO.eprintln s!"error: {sp}: {e}"
          return 3
        | .ok (chain, travel) =>
          pure { lay with chain, wheelTravel := travel }
    let lay ← match circPath with
      | none => pure lay
      | some cp => do
        let ctext ← try IO.FS.readFile cp catch e => do
          IO.eprintln s!"error: cannot read {cp}: {e}"; return 2
        match Layout.parseCircuitText ctext with
        | .error errs =>
          for e in errs do IO.eprintln s!"error: {cp}: {e}"
          return 3
        | .ok c => pure { lay with circuit := some c }
    let d ← match framePath with
      | none => pure (some lay)
      | some fp => do
        let ftext ← try IO.FS.readFile fp catch e => do
          IO.eprintln s!"error: cannot read {fp}: {e}"; return 2
        match Parse.parseText ftext with
        | .error errs =>
          for e in errs do IO.eprintln s!"error: {fp}: {e}"
          IO.eprintln s!"{errs.length} problem(s); frame rejected before any rule was checked"
          pure none
        | .ok vd =>
          let m := mergeFrame vd.1 lay
          match Layout.layoutDiag m with
          | [] => pure (some m)
          | errs =>
            for e in errs do IO.eprintln s!"error: frame and layout together: {e}"
            pure none
    let some d := d | return 3
    let run ← match partsPath with
      | none => pure (evaluateLayout d strict framePath.isSome)
      | some pp => do
        let ptext ← try IO.FS.readFile pp catch e => do
          IO.eprintln s!"error: cannot read {pp}: {e}"; return 2
        match Layout.parsePartsText lay ptext with
        | .error errs =>
          for e in errs do IO.eprintln s!"error: {pp}: {e}"
          return 3
        | .ok R0 =>
          let R := tagParts d R0
          pure (withParts R d (evaluateLayout d strict framePath.isSome (lookReal R)))
    if json then IO.println (renderJson run).compress
    else IO.println (renderText run all)
    return (if run.rules.any (·.status == .fail) then 1 else 0)
