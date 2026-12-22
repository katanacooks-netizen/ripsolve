#!/bin/bash
# solana/build.sh [PERCOLATOR]   compiles SolanaCounter.lean to solana/build/counter.so
# PERCOLATOR: a percolator-lean checkout with the modules named in solana/README.md built (default: next to this clone)
set -euo pipefail
here=$(cd "$(dirname "$(realpath "$0")")" && pwd)
project=$(realpath "${1:-$here/../../percolator-lean}")
export PATH="$HOME/.elan/bin:$PATH"
lib=$project/.lake/build/lib/lean
mkdir -p "$here/build" "$lib"
cd "$project"
# the compiled module goes next to the library's own, where the compiler and ripsolve both look for it
lake env lean -R "$here" -o "$lib/SolanaCounter.olean" -i "$lib/SolanaCounter.ilean" "$here/SolanaCounter.lean"
lake env "$project/.lake/packages/lean-svm/.lake/build/bin/lean-svm" build SolanaCounter SolanaCounter.entrypoint -o "$here/build/counter.so"
ls -l "$here/build/counter.so"
