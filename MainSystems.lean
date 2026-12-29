import Fsae
import Fsae.SystemsParse
import Fsae.RealPartsParse

/-!
`systems-check SYSTEMS --layout LAYOUT --frame DESIGN [--suspension SUSP] [--parts PARTS] [--json] [--strict]`

Checks the car systems (`systems.json`, format `fsae-car-systems`: lines, hoses, cables and wiring) against
the layout and the frame. The parts drawn as boxes are checked by `layout-check`.

`--parts PARTS` reads the real parts (`parts.json`), as in `layout-check`.

`systems-check --rules` lists the rule ids, texts and readings as JSON; it needs no files.

Sections of the file that no check reads yet are named on stderr.

Exit codes: 0 no rule fails, 1 at least one "must" rule fails, 2 usage or file error, 3 a file was rejected
by its parser.
-/

open Fsae

def usage : String := "usage: systems-check SYSTEMS --layout LAYOUT --frame DESIGN [--suspension SUSP] [--parts PARTS] [--json] [--strict]"

/-- Split `--KEY PATH` out of the arguments. -/
def takeOpt (key : String) : List String → Option String × List String
  | a :: p :: rest =>
    if a == key then let (_, r) := takeOpt key rest; (some p, r)
    else let (v, r) := takeOpt key (p :: rest); (v, a :: r)
  | other => (none, other)

/-- Read a file and parse it; problems go to stderr. -/
def load (path : String) (parse : String → Except (List String) α) : IO (Except UInt32 α) := do
  let text ← try IO.FS.readFile path catch e => do
    IO.eprintln s!"error: cannot read {path}: {e}"; return .error 2
  match parse text with
  | .error errs =>
    for e in errs do IO.eprintln s!"error: {path}: {e}"
    return .error 3
  | .ok x => return .ok x

def rulesJson : Lean.Json :=
  .arr (systemsChecks.map fun c => .mkObj [("id", .str c.id), ("rule", .str ((systemsTexts.lookup c.id).getD (layoutText c.id))),
    ("statement", .str c.statement), ("needsEvidence", .bool (systemsNotes.lookup c.id).isSome)]).toArray

def main (args0 : List String) : IO UInt32 := do
  if args0 == ["--rules"] then do IO.println rulesJson.compress; return 0
  if ["--layout", "--frame", "--suspension", "--parts"].any (args0.getLast? == some ·) then
    do IO.eprintln usage; return 2
  let (layoutPath, args1) := takeOpt "--layout" args0
  let (framePath, args2) := takeOpt "--frame" args1
  let (suspPath, args3) := takeOpt "--suspension" args2
  let (partsPath, args) := takeOpt "--parts" args3
  if let some bad := args.find? (fun a => a.startsWith "--" && !["--json", "--strict"].contains a) then
    IO.eprintln s!"unknown option {bad}"; IO.eprintln usage; return 2
  let ([path], some lp, some fp) := (args.filter (fun a => !a.startsWith "--"), layoutPath, framePath)
    | do IO.eprintln usage; return 2
  let (sys, unread) ← match ← load path Layout.parseSystemsText with
    | .error c => return c
    | .ok s => pure s
  let lay ← match ← load lp Layout.parseText with
    | .error c => return c
    | .ok l => pure l
  let frame ← match ← load fp Parse.parseText with
    | .error c => return c
    | .ok vd => pure vd.1
  let lay ← match suspPath with
    | none => pure lay
    | some sp => match ← load sp Layout.parseSuspensionText with
      | .error c => return c
      | .ok (chain, travel) => pure { lay with chain, wheelTravel := travel }
  let d := mergeFrame frame { lay with systems := some sys }
  let errs := Layout.layoutDiag d
  if !errs.isEmpty then
    for e in errs do IO.eprintln s!"error: frame and layout together: {e}"
    return 3
  if !unread.isEmpty then IO.eprintln s!"note: sections not checked yet: {", ".intercalate unread}"
  let run ← match partsPath with
    | none => pure (evaluateSystems d (args.contains "--strict"))
    | some pp => match ← load pp (Layout.parsePartsText lay) with
      | .error c => return c
      | .ok R0 =>
        let R := tagParts d R0
        pure (withParts R d (evaluateSystems d (args.contains "--strict") (lookReal R)))
  if args.contains "--json" then IO.println (renderJson run).compress
  else IO.println (renderText run false)
  return (if run.rules.any (·.status == .fail) then 1 else 0)
