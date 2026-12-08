#!/usr/bin/env bash
# Proof hygiene: build the proofs, forbid escape hatches, and list the axioms
# every verified rule depends on. Exit 1 on any problem.
set -euo pipefail
cd "$(dirname "$0")/.."

lake build ChassisProofs >/dev/null

bad=$(grep -rnE '\bsorry\b|\badmit\b|native_decide|^\s*axiom\b|implemented_by|@\[extern' \
        Chassis ChassisProofs ChassisTest Main.lean MainCheck.lean MainLayout.lean || true)
if [ -n "$bad" ]; then
  echo "forbidden construct found:"; echo "$bad"; exit 1
fi

tmp=$(mktemp -d)/Audit.lean
cat > "$tmp" <<'LEAN'
import ChassisProofs
#print axioms Chassis.all_checks_verified
#print axioms Chassis.verified
#print axioms Chassis.layout_checks_verified
#print axioms Chassis.layoutVerified
#print axioms Chassis.layout_frame_checks_verified
#print axioms Chassis.layoutFrameVerified
#print axioms Chassis.diagnose_eq_nil_iff
#print axioms Chassis.idealise_close
#print axioms Chassis.frontSnap_close
#print axioms Chassis.levelSnap_close
#print axioms Chassis.lateralSnap_close
#print axioms Chassis.idealiseSeg_lateral
#print axioms Chassis.bendMoves_moved2
#print axioms Chassis.VerifiedRule.sound_idealised
#print axioms Chassis.VerifiedRule.refute_idealised
LEAN
out=$(lake env lean "$tmp")
echo "$out"
if echo "$out" | grep -q "sorryAx"; then echo "sorry in a proof"; exit 1; fi
extra=$(echo "$out" | grep -o "\[[^]]*\]" | tr -d '[] ' | tr ',' '\n' | sort -u | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
if [ -n "$extra" ]; then echo "unexpected axioms: $extra"; exit 1; fi
echo "proofs OK: only propext, Classical.choice, Quot.sound"
python3 tools/gen_proof_manifest.py --check
