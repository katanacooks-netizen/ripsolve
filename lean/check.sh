#!/bin/sh
# lean/check.sh FILE.lean    compile one file against the copied library; errors only, then the axioms
# lean-lib is read-only (another agent reads it): our own modules are compiled into .state/lean
cd "$(dirname "$0")/.." && mkdir -p .state/lean && export LEAN_PATH="$PWD/.state/lean:$PWD/lean-lib" PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
for m in Ripsolve RipsolveTx; do
  [ .state/lean/$m.olean -nt lean/$m.lean ] && [ $m = Ripsolve -o .state/lean/$m.olean -nt .state/lean/Ripsolve.olean ] || nice lean -j2 -o .state/lean/$m.olean lean/$m.lean || exit 1
done
out=$(systemd-run --user --scope -q -p MemoryMax=16G timeout 600 nice lean -j2 "$1" 2>&1); rc=$?
echo "$out" | grep -E -A12 'error|sorry' | cut -c1-200 | head -${LINES_MAX:-40}
echo "$out" | grep -A1 'depends on axioms\|does not depend'
[ $rc = 0 ] && ! echo "$out" | grep -q sorry && echo "ACCEPTED by Lean" || { echo "REJECTED by Lean"; exit 1; }
