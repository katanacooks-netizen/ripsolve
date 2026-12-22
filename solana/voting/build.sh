#!/bin/bash
# solana/voting/build.sh [PERCOLATOR]   compiles SolanaVoting.lean to solana/voting/build/voting.so
# PERCOLATOR: a percolator-lean checkout built as in solana/README.md (default: next to this clone)
set -euo pipefail
here=$(cd "$(dirname "$(realpath "$0")")" && pwd)
project=$(realpath "${1:-$here/../../../percolator-lean}")
export PATH="$HOME/.elan/bin:$PATH"
lib=$project/.lake/build/lib/lean
mkdir -p "$here/build" "$lib"
cd "$project"
[ -f .lake/packages/lean-svm/.lake/build/lib/lean/LeanSVM/Token2022.olean ] || lake build LeanSVM.Token2022
lake env lean -R "$here" -o "$lib/SolanaVoting.olean" -i "$lib/SolanaVoting.ilean" "$here/SolanaVoting.lean"
lake env "$project/.lake/packages/lean-svm/.lake/build/bin/lean-svm" build SolanaVoting SolanaVoting.entrypoint -o "$here/build/voting.so"
sha256sum "$here/build/voting.so" | cut -d' ' -f1
