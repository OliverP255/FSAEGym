import FsaeProofs

/-!
# Proof manifest generator

Writes, as JSON, what each check `fsae-check` runs is proved against: its
statement over ℝ (`Spec`), the theorem that proves the check correct about it,
and the axioms that theorem depends on. Everything is read from the elaborated
`Fsae.verified` list. `all_checks_verified` ties that list to
`Fsae.allChecks` by `rfl`, so the manifest names the real proofs.

Run through `tools/gen_proof_manifest.py`, which adds the source text and a
digest of the sources. Output path: `$MANIFEST_OUT`.
-/

open Lean Meta Elab Command

namespace ManifestGen

def modulePath (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i => (env.header.moduleNames[i.toNat]!.toString.replace "." "/") ++ ".lean"
  | none => "?"

def declJ (n : Name) : MetaM Json := do
  let env ← getEnv
  unless env.contains n do throwError "unknown declaration {n}"
  let r ← findDeclarationRanges? n
  let doc ← findDocString? env n
  let axs ← collectAxioms n
  let kind := match env.find? n with
    | some (.thmInfo _) => "theorem"
    | some (.defnInfo _) => "def"
    | _ => "other"
  return Json.mkObj [("name", toJson n.toString), ("kind", toJson kind), ("file", toJson (modulePath env n)),
    ("line", toJson (r.map (·.selectionRange.pos.line) |>.getD 0)),
    ("startLine", toJson (r.map (·.range.pos.line) |>.getD 0)),
    ("endLine", toJson (r.map (·.range.endPos.line) |>.getD 0)),
    ("doc", toJson (doc.getD "")),
    ("axioms", toJson ((axs.map (·.toString)).qsort (· < ·)).toList)]

partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e := (← instantiateMVars e).consumeMData
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return h :: (← listElems t)
  | (``List.nil, #[_]) => return []
  | _ =>
    let e' ← whnfR e
    if e' == e then throwError "unexpected form in Fsae.verified: {e}" else listElems e'

def constOf (what : String) (e : Expr) : MetaM Name :=
  match e.consumeMData.getAppFn with
  | .const n _ => pure n
  | _ => throwError "{what} is not a constant: {e}"

/-- One entry of `verified`: the check, its Spec (as a declaration plus the
arguments it is applied to), and the theorem. -/
def entryJ (id reading : String) (e : Expr) : MetaM Json := do
  match e.consumeMData.getAppFnArgs with
  | (``Fsae.VerifiedRule.mk, #[entry, spec, proof]) =>
    let check ← constOf "check" entry
    let specN ← constOf "Spec" spec
    let thm ← constOf "proof" proof
    return Json.mkObj [("id", toJson id), ("reading", toJson reading), ("check", toJson check.toString),
      ("spec", ← declJ specN), ("specArgs", toJson ""), ("theorem", ← declJ thm), ("via", Json.null)]
  | (``Fsae.roleSizeRule, #[entry, roles, _]) =>
    let check ← constOf "check" entry
    let used (n : Name) : MetaM (Array Name) := do
      return match ← getConstInfo n with
        | .thmInfo t => t.value.getUsedConstants
        | .defnInfo t => t.value.getUsedConstants
        | _ => #[]
    let direct ← used ``Fsae.roleSizeRule
    -- Tactic proofs inside `roleSizeRule` are compiled to auxiliary lemmas `roleSizeRule.proof_*`.
    let aux ← (direct.filter (``Fsae.roleSizeRule).isPrefixOf).mapM used
    let body := aux.foldl (· ++ ·) direct
    unless body.contains ``Fsae.decides_roleSize && body.contains ``Fsae.RoleSizeSpec do
      throwError "roleSizeRule no longer uses RoleSizeSpec / decides_roleSize"
    let args := toString (← ppExpr roles)
    -- `roleSizeRule e roles h` is ⟨e, RoleSizeSpec roles, fun d => … Decides.all … decides_roleSize⟩.
    let thm ← declJ ``Fsae.decides_roleSize
    return Json.mkObj [("id", toJson id), ("reading", toJson reading), ("check", toJson check.toString),
      ("spec", ← declJ ``Fsae.RoleSizeSpec), ("specArgs", toJson args), ("theorem", thm),
      ("via", ← declJ ``Fsae.roleSizeRule)]
  | _ => throwError "unexpected entry in Fsae.verified: {e}"

/-- Theorems about the whole run that the audit page cites. -/
def framework : List Name := [
  ``Fsae.all_checks_verified, ``Fsae.layout_checks_verified, ``Fsae.layout_frame_checks_verified, ``Fsae.systems_checks_verified,
  ``Fsae.detail_checks_verified, ``Fsae.Cond.decides,
  ``Fsae.VerifiedRule.sound, ``Fsae.VerifiedRule.refute,
  ``Fsae.diagnose_eq_nil_iff,
  ``Fsae.idealise_close, ``Fsae.frontSnap_close, ``Fsae.levelSnap_close, ``Fsae.lateralSnap_close,
  ``Fsae.idealiseSeg_lateral, ``Fsae.bendMoves_moved2,
  ``Fsae.VerifiedRule.sound_idealised, ``Fsae.VerifiedRule.refute_idealised]

def entriesJ (list : Name) (rs : List Fsae.VerifiedRule) : MetaM (List Json) := do
  let elems ← listElems (← getConstInfoDefn list).value
  let ids := rs.map fun r => (r.entry.id, r.entry.reading)
  unless ids.length == elems.length do throwError "{list}: {ids.length} entries but {elems.length} terms"
  (ids.zip elems).mapM fun ((id, reading), e) => entryJ id reading e

def run : MetaM Unit := do
  let some out ← IO.getEnv "MANIFEST_OUT" | throwError "set MANIFEST_OUT"
  let checks ← entriesJ ``Fsae.verified Fsae.verified
  let layout ← entriesJ ``Fsae.layoutVerified Fsae.layoutVerified
  -- The frame-only additions (the rest of layoutFrameVerified is layoutVerified).
  let extra ← entriesJ ``Fsae.layoutFrameExtra Fsae.layoutFrameExtra
  let systems ← entriesJ ``Fsae.systemsVerified Fsae.systemsVerified
  let fw ← framework.mapM declJ
  let j := Json.mkObj [("format", toJson "fsae-proof-manifest"), ("formatVersion", toJson 1),
    ("lean", toJson Lean.versionString), ("checks", toJson checks),
    ("layoutChecks", toJson layout), ("layoutFrameChecks", toJson extra), ("systemsChecks", toJson systems), ("framework", toJson fw)]
  IO.FS.writeFile out (j.pretty ++ "\n")

end ManifestGen

#eval ManifestGen.run
