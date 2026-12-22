#!/bin/bash
# targets/run.sh [PROJECT] [--slow]: every true statement must be proved, every false one refused with inputs, and those in gap/ left undecided: `false` there would be wrong.
# PROJECT: a compiled percolator-lean checkout; without it, the modules in .state/lib. --slow adds the Op 4 computation (minutes).
cd "$(dirname "$0")/.."; start=$(date +%s); slow= project=
for a in "$@"; do case $a in --slow) slow=1;; *) project=$a;; esac; done
mkdir -p .state; exec 9> .state/suite.lock; flock -n 9 || { echo "another run is active"; exit 1; }
if [ -n "$project" ]; then . lean/project.sh "$project"; else export LIB=$PWD/.state/lib RIPSOLVE_DUMP_DIR=$PWD/.state/gen; sh lean/build.sh | grep -v "rc=0" | grep . && exit 1; fi
ROWS=$RIPSOLVE_DUMP_DIR; export LEAN_J=2 RUNS=$(mktemp -d "$PWD/.state/suite.XXXXXX"); trap 'rm -rf "$RUNS"' EXIT
has() { local p; for p in ${LIB//:/ }; do [ -e "$p/$1.olean" ] && return; done; return 1; }
list= ; for f in targets/*.lean targets/rows/*.lean targets/false/*.lean targets/gap/*.lean targets/partial/*.lean; do
  need=$(grep -h "^import " "$f" | cut -d' ' -f2 | tr . /)
  if echo "$need $f" | grep -qE "^OpOutcome$|OpOutcomeOracleCompute|gap/OraclePays"; then [ -n "$slow" ] || { echo "skipped $f: only with --slow"; continue; }; fi
  if echo "$need" | grep -qx OpOutcome && [ ! -e "$ROWS/OpOutcome.key" -o "$(cat "$ROWS/OpOutcome.key" 2>/dev/null)" != "$LIB $(sha1sum rows/OpOutcome.lean)" ]; then
    r=$(GEN=$ROWS T=200 sh lean/gen.sh rows/OpOutcome.lean OpOutcome.olean); case $r in *"rc=0"*) echo "$LIB $(sha1sum rows/OpOutcome.lean)" > "$ROWS/OpOutcome.key";; *) echo "skipped $f: rows/OpOutcome.lean does not compile with this project"; continue;; esac
  fi
  miss=; for m in $need; do [ $m = OpOutcome ] || has $m || miss="$miss $m"; done
  [ -z "$miss" ] || { echo "skipped $f: not compiled there:$miss"; continue; }
  list="$list $f"
done
one() {
  d=$RUNS/$(echo "$1" | tr /. __); mkdir -p "$d"
  case $1 in targets/partial/*)
    # some of it is open: every answer that its first line expects, exit code 3, and nothing else changed
    o=$(timeout 400 target/release/ripsolve prove "$1" "$d/out.lean" --partial); rc=$?; bad=
    while read -r w; do echo "$o" | grep -q "^$w\b" || bad="$bad [$w]"; done < <(sed -n '1s/^-- expect: //p' "$1" | sed 's/; /\n/g')
    [ $rc = 3 ] && [ "$(grep -c "by ripsolve" "$d/out.lean")" = "$(( $(grep -c "by ripsolve" "$1") - $(echo "$o" | grep -c "^ok") ))" ] || bad="$bad [file]"
    if [ -z "$bad" ]; then echo "ok $1: partial, $(echo "$o" | tail -1 | cut -d, -f1)"; else echo "FAILED $1: missing$bad"; echo "$o" | cut -c1-300; fi; return;;
  esac
  o=$(timeout 400 target/release/ripsolve prove "$1" "$d/out.lean"); rc=$?
  case $1 in
    targets/false/*) if echo "$o" | grep -q "^false" && ! echo "$o" | grep -qE "^(ok|gap)"; then echo "refused $1"; else echo "NOT REFUSED $1: $o" | head -5; fi;;
    targets/gap/*) if echo "$o" | grep -q "^gap" && ! echo "$o" | grep -qE "^(false|ok)"; then echo "undecided $1"; else echo "WRONG $1: $o" | head -5; fi;;
    *) if [ $rc = 0 ]; then echo "ok $1: $(echo "$o" | grep -c "^ok") theorems, $(echo "$o" | tail -1 | cut -d, -f1)"; else echo "FAILED $1"; echo "$o" | grep -v "^ok" | cut -c1-300; fi;;
  esac
}
export -f one
# slow ones first
echo $list | tr ' ' '\n' | grep . | awk '{print ($0 ~ /Op4|OpOutcome|false\/M/ ? 0 : 1), $0}' | sort -s -k1,1 | cut -d' ' -f2 | xargs -P "${JOBS:-3}" -I{} bash -c 'one {}' > "$RUNS/log"; sort "$RUNS/log"
bad=$(grep -cE "^(FAILED|NOT REFUSED|WRONG)" "$RUNS/log")
echo "$(grep -c "^ok" "$RUNS/log") files ok, $(grep -c "^refused" "$RUNS/log") false ones refused, $(grep -c "^undecided" "$RUNS/log") left undecided, $bad bad, $(( $(date +%s) - start )) s"
[ "$bad" = 0 ]
