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
cd "$root" && mkdir -p .state
. lean/project.sh "$project"
[ $mode = needed ] && exec target/release/ripsolve needed "$file"
[ $DIFFERS = 1 ] || exec target/release/ripsolve prove "$file" "$out"
# proved with this clone's helper: does it also hold with the helper that the project has?
mkdir -p .state/run/$$-new; new=$root/.state/run/$$-new/out.lean; trap 'rm -rf "$root/.state/run/$$-new"' EXIT
target/release/ripsolve prove "$file" "$new" | sed "s|: $new| with this clone's helper|"
why="the helper in PROJECT is older or missing; copy $root/lean/$helper.lean to $helper.lean there and rebuild: lake build Percolator.Verify.Ripsolve"
[ -f "$lib/$helper.olean" ] && case $(LIB=$THEIRS GEN=$RIPSOLVE_DUMP_DIR T=40 sh lean/gen.sh "$new") in *"rc=0"*) why=;; esac
if [ -z "$why" ]; then cp "$new" "$out"; echo "also checked with PROJECT's own helper: $out"; else echo "nothing written: $why"; exit 1; fi
