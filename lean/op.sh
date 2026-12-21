#!/bin/sh
# lean/op.sh PROGRAM OP MODULE HANDLER    dump, import, generate, check
cd "$(dirname "$0")/.." && lean/dump.sh "$3" "$4" > lean/$1.json && target/release/ripsolve $1 import lean/$1.json $2 $3 &&
target/release/ripsolve $1 lean lean/$1.json $2 > lean/gen/$1.lean && lean/check.sh lean/gen/$1.lean
