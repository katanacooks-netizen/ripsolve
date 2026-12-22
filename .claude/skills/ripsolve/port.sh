#!/bin/bash
# port.sh PROJECT REV FILE OUT.lean HANDLER..
#   After a port to the DSL: for each HANDLER in FILE (such as Percolator/RewardModule.lean) prove `HANDLER_eq`, "the ported handler equals
#   its text at commit REV", for every input and state. Nothing to write: the old text comes from git. PROJECT needs FILE's module compiled.
#   OUT.lean gets the theorems that Lean accepted, as plain Lean without this tool. Exit code 0: all, 3: some, 1: none,
#   4: a handler and all it reaches have the same text at REV, so REV is not the commit before the port.
set -uo pipefail
root=$(cd "$(dirname "$(realpath "$0")")/../../.." && pwd)
[ $# -ge 5 ] || { sed -n 2,6p "$0"; exit 2; }
project=$(realpath "$1") rev=$2 file=$3 out=$(realpath -m "$4"); shift 4
lib=$project/.lake/build/lib/lean; module=$(echo "${file%.lean}" | tr / .)
[ -f "$lib/${file%.lean}.olean" ] || { echo "not compiled: lake build $module"; exit 2; }
built=$(stat -c %Y%s "$lib/${file%.lean}.olean")
LEAN=$(cd "$project" && elan which lean) || exit 2
tmp=$(mktemp -d)
# every Lean run of this call ends with it: `timeout` passes the signal on to its own process group
clean() { trap - EXIT; for p in $(cat "$tmp"/*.pid 2>/dev/null); do tr '\0' ' ' < "/proc/$p/cmdline" 2>/dev/null | grep -qF "$tmp" && kill -TERM "$p"; done; rm -rf "$tmp"; }
trap clean EXIT; trap 'clean; exit 130' INT TERM HUP
export LEAN_PATH=$tmp:$lib; for p in "$project"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH=$LEAN_PATH:$p; done
run() { local t=$1 pid; shift; timeout -k 5 "$t" systemd-run --user --scope -q -p MemoryMax=12G nice "$LEAN" -j1 "$@" & pid=$!; echo $pid > "$tmp/$pid.pid"; wait $pid; local rc=$?; rm -f "$tmp/$pid.pid"; return $rc; }
for t in PortEq PortEqWhole; do (cd "$root/lean" && run 100 -o "$tmp/$t.olean" $t.lean) & wait $! || exit 2; done
touch "$tmp/start"
# action by action; when that fails, the whole handler at once. The first one's answer stays if both fail, unless it ran out of time.
one() {
  trap - EXIT INT TERM HUP; local h=$1 rc; export PORT_USES="$tmp/$h.uses" PORT_SCRIPT="$tmp/$h.script"
  run "${T:-300}" "$tmp/$h.lean" > "$tmp/$h.out" 2>&1; rc=$?
  if [ $rc != 0 ]; then
    rm -f "$tmp/$h.script"; run "${T:-300}" "$tmp/$h.whole.lean" > "$tmp/$h.out2" 2>&1; local rc2=$?
    if [ $rc2 = 0 ] || { [ $rc = 124 ] && grep -q "first difference" "$tmp/$h.out2"; }; then rc=$rc2; mv "$tmp/$h.out2" "$tmp/$h.out"; fi
  fi
  echo $rc > "$tmp/$h.rc"
}
python3 "$root/lean/port.py" "$project" "$rev" "$file" "$module" "$tmp" "$@" || exit 2
# the handlers, then every definition they reach that is not what it was at REV, and so on
todo=("$@")
while [ ${#todo[@]} -gt 0 ]; do
  for h in "${todo[@]}"; do one "$h" & while [ "$(jobs -rp | wc -l)" -ge 4 ]; do wait -n; done; done; wait
  python3 "$root/lean/port.py" --helpers "$tmp" > "$tmp/next" || exit 2
  mapfile -t todo < <(grep . "$tmp/next")
done
[ "$(stat -c %Y%s "$lib/${file%.lean}.olean" 2>/dev/null)" = "$built" ] || { echo "$module was rebuilt during this run, so nothing is known: run it again after the build"; exit 2; }
python3 "$root/lean/port.py" --collect "$tmp" "$out" "$@"; code=$?
[ $code = 1 ] && exit 1
[ -f "$tmp/check.lean" ] || exit $code
# the finished file alone, and only the three standard axioms
if ! run "${T:-300}" "$tmp/check.lean" > "$tmp/final" 2>&1 || ! grep -q "depends on axioms" "$tmp/final" || tr "\n" " " < "$tmp/final" | grep -oE "axioms: \[[^]]*\]" | sed "s/axioms: \[//;s/\]//" | tr "," "\n" | tr -d " " | grep -vE "^(propext|Classical.choice|Quot.sound)?$"; then head -5 "$tmp/final"; echo "the assembled file does not compile: please report"; mv "$out" "$out.bad"; exit 1; fi
echo "wrote $out"; exit $code
