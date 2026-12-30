#!/usr/bin/env bash
# Builds the full development: core, omega >= 6 (K0..K5) and omega >= 7 (K6).
# The K6 certificate has 292 files; they are built 7 at a time to keep memory below ~25 GB.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build Opn Opn.OmegaSix
lake build Opn.Certs.K6.States
N=$(ls Opn/Certs/K6/P*.lean | wc -l)
B=${BATCH:-7}
for ((i=0; i<N; i+=B)); do
  T=""
  for ((j=i; j<i+B && j<N; j++)); do T="$T Opn.Certs.K6.P$j"; done
  lake build $T
done
lake build Opn.OmegaSeven
cat > /tmp/opn_axioms.lean <<'LEAN'
import Opn.OmegaSeven
#print axioms Opn.odd_perfect_omega_ge_seven
LEAN
lake env lean /tmp/opn_axioms.lean
