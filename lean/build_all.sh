#!/usr/bin/env bash
# Builds the full development: checker and soundness, omega >= 7 (CertsV, k = 0..6) and all three
# omega >= 8 proofs (CertsK7, CertsK7V, CertsK7X), then prints the axioms of the final theorems.
# LEAN_NUM_THREADS=2 keeps memory at about 7 GB per Lean process.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake exe cache get
lake build Opn Opn.OmegaV
lake build Opn.OmegaEight
lake build Opn.OmegaEightV
lake build Opn.OmegaEightX
T=$(mktemp --suffix=.lean)
cat > "$T" <<'LEAN'
import Opn.OmegaEight
import Opn.OmegaEightV
import Opn.OmegaEightX
#print axioms Opn.odd_perfect_omega_ge_seven_v
#print axioms Opn.odd_perfect_omega_ge_eight
#print axioms Opn.odd_perfect_omega_ge_eight_v
#print axioms Opn.odd_perfect_omega_ge_eight_x
LEAN
lake env lean "$T"
rm -f "$T"
