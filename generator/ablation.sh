#!/bin/bash
# Ablation: tree size with each optimisation switched off (one at a time).
# Usage: ablation.sh K [WORKERS] [TIMEOUT_SECONDS] [PARALLEL]
#   k <= 6: certgen_exp.py, PARALLEL variants at once, each under a 3 GB cgroup cap
#   k = 7 : count_k.py with WORKERS workers, one variant at a time; a run stopped by the timeout
#           is reported with its last progress line (a lower bound on the tree size)
K=$1; W=${2:-6}; T=${3:-3600}; PAR=${4:-4}
D=$(cd "$(dirname "$0")" && pwd)
OUT=${ABL_OUT:-$D/ablation/k$K}; mkdir -p $OUT
BASE="CAPX=14 HARDX=40 EXPB=1 LADDER=50 LADDERX=40 UPMODE=primes SKIPFIX=10 V3=1 SCAN=100000 VRU=1 UNB=1 QUICKOVER=1 XSCAN=100000 LADDER2=10000"
declare -A OFF=( [full]="" [noVR]="V3=0" [noVRU]="VRU=0" [noSCAN]="SCAN=0" [noXSCAN]="XSCAN=0"
                 [noEXPB]="EXPB=0" [noLADDER]="LADDER=0" [noLADDER2]="LADDER2=0" [noUNB]="UNB=0"
                 [noSKIPFIX]="SKIPFIX=" [simpleUP]="UPMODE=simple" [noQUICKOVER]="QUICKOVER=0" )
NAMES="full noVR noVRU noSCAN noXSCAN noEXPB noLADDER noLADDER2 noUNB noSKIPFIX simpleUP noQUICKOVER"
run6() {
  name=$1; envs="$BASE ${OFF[$name]}"
  t0=$(date +%s)
  env $envs NOOUT=1 PYTHONPATH=$D systemd-run --user --scope -q -p MemoryMax=3G -p MemorySwapMax=0 \
      nice -n 19 timeout $T python3 $D/certgen_exp.py $K > $OUT/$name.out 2>&1
  rc=$?
  echo "$name | rc=$rc wall=$(( $(date +%s) - t0 ))s | $(tail -1 $OUT/$name.out)" >> $OUT/results.txt
}
if [ "$K" -le 6 ]; then
  for name in $NAMES; do
    while [ $(jobs -rp | wc -l) -ge $PAR ]; do sleep 2; done
    run6 $name &
  done
  wait
else
  for name in $NAMES; do
    d=$OUT/$name; mkdir -p $d; cd $d
    t0=$(date +%s)
    env $BASE ${OFF[$name]} PYTHONPATH=$D nice -n 19 timeout $T python3 $D/count_k.py $K $W 200000 2 > out.txt 2>&1
    rc=$?
    echo "$name | rc=$rc wall=$(( $(date +%s) - t0 ))s | $(tail -1 count_k$K.log)" >> $OUT/results.txt
  done
fi
echo "ablation k=$K finished $(date)" >> $OUT/results.txt
