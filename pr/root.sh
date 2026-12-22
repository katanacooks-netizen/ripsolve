#!/bin/sh
# pr/root.sh   after pr/check.sh: import everything the patched Percolator.lean imports, so a name declared twice is an error
cd "$(dirname "$0")/.."; L=/home/ubuntu/build-tree/bc2a0c6/src; P=$L/.lake/packages; O=$PWD/.state/pr
pgrep -f 'build-strict.sh' >/dev/null && { echo "a strict build is running: stop"; exit 1; }
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
export LEAN_PATH="$O:$P/lean-svm/.lake/build/lib/lean:$P/batteries/.lake/build/lib/lean:$P/Qq/.lake/build/lib/lean:$P/iris/.lake/build/lib/lean"
cp $L/Percolator.lean .state/Root.lean && patch -s .state/Root.lean pr/root.patch || exit 1
systemd-run --user --scope -q -p MemoryMax=16G timeout 900 nice lean -j2 .state/Root.lean && echo "root ACCEPTED at $(git -C $L log -1 --format=%h)"
