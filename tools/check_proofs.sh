#!/usr/bin/env bash
# Proof hygiene: build the proofs, forbid escape hatches, and list the axioms
# every verified rule depends on. Exit 1 on any problem.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build FsaeProofs >/dev/null

bad=$(grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|@\[extern' \
        Fsae FsaeProofs FsaeTest Main.lean MainCheck.lean MainLayout.lean MainSystems.lean MainDetails.lean || true)
if [ -n "$bad" ]; then
  echo "forbidden construct found:"; echo "$bad"; exit 1
fi

tmp=$(mktemp -d)/Audit.lean
cat > "$tmp" <<'LEAN'
import FsaeProofs
#print axioms Fsae.all_checks_verified
#print axioms Fsae.verified
#print axioms Fsae.layout_checks_verified
#print axioms Fsae.layoutVerified
#print axioms Fsae.layout_frame_checks_verified
#print axioms Fsae.layoutFrameVerified
#print axioms Fsae.systems_checks_verified
#print axioms Fsae.systemsVerified
#print axioms Fsae.detail_checks_verified
#print axioms Fsae.detailVerified
#print axioms Fsae.diagnose_eq_nil_iff
#print axioms Fsae.idealise_close
#print axioms Fsae.frontSnap_close
#print axioms Fsae.levelSnap_close
#print axioms Fsae.lateralSnap_close
#print axioms Fsae.idealiseSeg_lateral
#print axioms Fsae.bendMoves_moved2
#print axioms Fsae.VerifiedRule.sound_idealised
#print axioms Fsae.VerifiedRule.refute_idealised
#print axioms Fsae.carried
#print axioms Fsae.CarriedRule.sound
#print axioms Fsae.CarriedRule.refute
#print axioms Fsae.Real.pass
#print axioms Fsae.Real.fail
#print axioms Fsae.T_1_7_2.carry
#print axioms Fsae.T_1_7_2.carry_no
#print axioms Fsae.regionTri_yes
#print axioms Fsae.regionTri_no
#print axioms Fsae.lookReal_eq
#print axioms Fsae.joinBoxes_within
#print axioms Fsae.growBoxes_same
#print axioms Fsae.inCover_eq
#print axioms Fsae.linkClear_sound
#print axioms Fsae.linkTri_yes
LEAN
out=$(lake env lean "$tmp")
echo "$out"
if echo "$out" | grep -q "sorryAx"; then echo "sorry in a proof"; exit 1; fi
extra=$(echo "$out" | grep -o "\[[^]]*\]" | tr -d '[] ' | tr ',' '\n' | sort -u | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
if [ -n "$extra" ]; then echo "unexpected axioms: $extra"; exit 1; fi
echo "proofs OK: only propext, Classical.choice, Quot.sound"
python3 tools/gen_proof_manifest.py --check
