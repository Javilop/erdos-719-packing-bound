#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
mkdir -p logs
lake build Erdos719FacePacking 2>&1 | tee logs/build.txt
LEAN_PATH="$(lake env printenv LEAN_PATH)"
test -n "$LEAN_PATH"
export LEAN_PATH
lean -j1 -DwarningAsError=true ci/Axioms.lean | tee logs/axioms.txt
diff -u lean.txt logs/axioms.txt
rc=0
lean -j1 -DwarningAsError=true ci/Negative.lean >logs/negative.txt 2>&1 || rc=$?
cat logs/negative.txt
test "$rc" = 1
python3 -B ci/controls.py
python3 -IB -u verify_sample.py | tee logs/sampling.txt
for m in CappedRates InverseLoad PackingBudget Cond; do
  leanchecker -v --fresh "$m" 2>&1 | tee "logs/kernel-$m.txt"
  grep -Fxq "replaying $m with --fresh" "logs/kernel-$m.txt"
done
printf 'Fresh kernel replay passed for the four proof roots.\n'
