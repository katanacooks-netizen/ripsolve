#!/bin/sh
# lean/build.sh: compile the helper that generated proofs import, and the printer that only the binary uses
cd "$(dirname "$0")/.." && T=200 OUT=$PWD/.state/lib/Percolator/Verify/Ripsolve.olean sh lean/gen.sh lean/Percolator/Verify/Ripsolve.lean x && OUT=$PWD/.state/gen/RipsolveDump.olean sh lean/gen.sh lean/RipsolveDump.lean x
