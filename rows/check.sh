#!/bin/sh
# rows/check.sh FILE.lean [OUT.olean]    check a ledger-row file against percolator-lean's own compiled library (read-only)
L=/home/ubuntu/build-tree/bc2a0c6/src/.lake
pgrep -f 'build-strict.sh' >/dev/null && { echo "a strict build is running: stop"; exit 1; }
git -C $L/.. merge-base --is-ancestor 985b2dc3 HEAD || { echo "library is older than 985b2dc"; exit 1; }
cd "$(dirname "$0")/.." && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_PATH="$L/build/lib/lean:$L/packages/lean-svm/.lake/build/lib/lean:$L/packages/batteries/.lake/build/lib/lean:$L/packages/Qq/.lake/build/lib/lean:$L/packages/iris/.lake/build/lib/lean:$PWD/.state/rows"
mkdir -p .state/rows
out=$(systemd-run --user --scope -q -p MemoryMax=16G timeout ${T:-600} nice lean -j2 ${2:+-o .state/rows/$2} "$1" 2>&1); rc=$?
echo "$out" | cut -c1-${W:-240} | head -${LINES_MAX:-60}
[ $rc = 0 ] && ! echo "$out" | grep -q sorry && echo "ACCEPTED by Lean" || { echo "REJECTED by Lean ($rc)"; exit 1; }
