#!/bin/sh
# pr/check.sh   compile the pull-request files, in order, against percolator-lean's own compiled library (read-only). Oleans go to .state/pr.
L=/home/ubuntu/build-tree/bc2a0c6/src/.lake
[ -z "$PRIV" ] && pgrep -f 'build-strict.sh' >/dev/null && { echo "a strict build is running: stop (PRIV=1 checks against our own 985b2dc copy)"; exit 1; }
cd "$(dirname "$0")/.." && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
B=$L/build/lib/lean; O=$PWD/.state/pr; mkdir -p "$O"
# one Percolator root: links to the compiled library, plus our own modules
[ -e "$O/Percolator" ] || cp -rs "$B/Percolator" "$O/Percolator"
P=$L/packages; export LEAN_PATH="$O:$P/lean-svm/.lake/build/lib/lean:$P/batteries/.lake/build/lib/lean:$P/Qq/.lake/build/lib/lean:$P/iris/.lake/build/lib/lean"
if [ -n "$PRIV" ]; then O=$PWD/.state/prpriv; [ -e "$O" ] || cp -rs "$PWD/.state/priv" "$O"; export LEAN_PATH="$O"; echo "checked against our copy of 985b2dc"
else git -C $L/.. log -1 --format='checked against percolator-lean %h'; fi
# Verify/Ripsolve.lean belongs to its own pull request; until percolator-lean has it, a snapshot in .state/helper is used
[ -L "$O/Percolator/Verify/Ripsolve.olean" ] || [ "$O/Percolator/Verify/Ripsolve.olean" -nt .state/helper/Percolator/Verify/Ripsolve.lean ] ||
  nice lean -j2 -o "$O/Percolator/Verify/Ripsolve.olean" .state/helper/Percolator/Verify/Ripsolve.lean || exit 1
for m in ${*:-Audit/OpOutcome Core/Proofs/OpOutcomeWords Core/Proofs/OpOutcomeKit Core/Proofs/OpOutcomeOracleCompute Core/Proofs/OpOutcomeOracleGenerated Core/Proofs/OpOutcomeOracleRules Core/Proofs/OpOutcomeInstances Core/Proofs/OpOutcomeCpi Oracles/Proofs/OracleCrankCall Oracles/Proofs/OracleCrankRules}; do
  [ -L "$O/Percolator/$m.olean" ] && { echo "$m exists upstream"; exit 1; }
  out=$(systemd-run --user --scope -q -p MemoryMax=16G timeout 900 nice lean -j4 -DautoImplicit=false -o "$O/Percolator/$m.olean" "pr/Percolator/$m.lean" 2>&1); rc=$?
  echo "$out" | cut -c1-260 | head -${LINES_MAX:-25}
  [ $rc = 0 ] && ! echo "$out" | grep -q sorry && echo "$m ACCEPTED" || { echo "$m REJECTED ($rc)"; exit 1; }
done
