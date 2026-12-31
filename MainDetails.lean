import Fsae
import Fsae.DetailChecks

/-!
`details-check DETAILS --layout LAYOUT --frame DESIGN [--json] [--all]`

Checks the design details (`details.json`, format `fsae-car-details`) against the layout and the frame. The fields are listed in
`docs/car-details.md`.

`details-check --rules` lists the rules and readings as JSON, and `details-check --schema` the sections and fields; they need no files.

Exit codes: 0 no rule fails, 1 at least one "must" rule fails, 2 usage or file error, 3 a file was rejected by its parser.
-/

open Fsae

def usage : String := "usage: details-check DETAILS --layout LAYOUT --frame DESIGN [--json] [--all]"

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

def main (args0 : List String) : IO UInt32 := do
  if args0 == ["--rules"] then do IO.println detailRulesJson.compress; return 0
  if args0 == ["--schema"] then do IO.println schemaJson.compress; return 0
  if ["--layout", "--frame"].any (args0.getLast? == some ·) then do IO.eprintln usage; return 2
  let (layoutPath, args1) := takeOpt "--layout" args0
  let (framePath, args) := takeOpt "--frame" args1
  if let some bad := args.find? (fun a => a.startsWith "--" && !["--json", "--all"].contains a) then
    IO.eprintln s!"unknown option {bad}"; IO.eprintln usage; return 2
  let ([path], some lp, some fp) := (args.filter (fun a => !a.startsWith "--"), layoutPath, framePath)
    | do IO.eprintln usage; return 2
  let details ← match ← load path DetailParse.text with
    | .error c => return c
    | .ok s => pure s
  let lay ← match ← load lp Layout.parseText with
    | .error c => return c
    | .ok l => pure l
  let frame ← match ← load fp Parse.parseText with
    | .error c => return c
    | .ok vd => pure vd.1
  let d := { mergeFrame frame lay with details }
  let errs := Layout.layoutDiag d
  if !errs.isEmpty then
    for e in errs do IO.eprintln s!"error: frame and layout together: {e}"
    return 3
  let run := evaluateDetails d false
  if args.contains "--json" then IO.println (renderJson run).compress
  else IO.println (renderText run (args.contains "--all"))
  return (if run.rules.any (·.status == .fail) then 1 else 0)
