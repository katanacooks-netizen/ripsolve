#!/bin/sh
# lean/dump.sh MODULE HANDLER > rule.json
cd "$(dirname "$0")/.." && export LEAN_PATH="$PWD/lean-lib" PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
exec nice timeout 300 lean -j2 --run lean/Dump.lean "$@"
