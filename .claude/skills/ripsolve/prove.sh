#!/bin/bash
# prove.sh PROJECT FILE.lean [OUT.lean]   prove every theorem in FILE that ends in `by ripsolve`, against PROJECT's compiled modules
# prove.sh PROJECT needed FILE.lean       which hypotheses of those theorems can be dropped
# prove.sh setup                          once per clone: build ripsolve, fetch z3
set -euo pipefail
root=$(cd "$(dirname "$(realpath "$0")")/../../.." && pwd)
if [ "${1:-}" = setup ]; then
  cd "$root" && cargo build --release -q 2>/dev/null || cargo build --release
  [ -x .venv/bin/z3 ] || { python3 -m venv .venv && .venv/bin/pip -q install z3-solver==4.15.4; }
  .venv/bin/z3 --version; exit
fi
[ $# -ge 2 ] || { sed -n 2,4p "$0"; exit 2; }
mode=prove; [ "$2" = needed ] && { mode=needed; set -- "$1" "$3"; }
project=$(realpath "$1") file=$(realpath "$2") out=$(realpath -m "${3:-${2%.lean}.proved.lean}")
[ -x "$root/target/release/ripsolve" ] && [ -x "${Z3:-$root/.venv/bin/z3}" ] || { echo "first run: $0 setup"; exit 2; }
helper=Percolator/Verify/Ripsolve
lib=$project/.lake/build/lib/lean
[ -f "$lib/$helper.olean" ] || { echo "helper not compiled in $project. Copy $root/lean/$helper.lean to $helper.lean there if it is missing, then: lake build Percolator.Verify.Ripsolve"; exit 2; }
for p in "$project"/.lake/packages/*/.lake/build/lib/lean; do [ -d "$p" ] && lib=$lib:$p; done
export LIB=$lib
cd "$root" && mkdir -p .state/gen
# one run at a time per clone: the runs share .state/gen
exec 9> .state/prove.lock; flock 9
key="$LIB $(stat -c %Y "$project/.lake/build/lib/lean/$helper.olean" lean/RipsolveDump.lean | tr '\n' ' ')"
if [ "$(cat .state/gen/key 2>/dev/null)" != "$key" ]; then
  r=$(sh lean/gen.sh lean/RipsolveDump.lean RipsolveDump.olean); case $r in *"rc=0"*) echo "$key" > .state/gen/key;; *) echo "$r"; exit 2;; esac
fi
[ $mode = needed ] && exec target/release/ripsolve needed "$file"
exec target/release/ripsolve prove "$file" "$out"
