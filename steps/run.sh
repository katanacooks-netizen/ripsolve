#!/bin/bash
# steps/run.sh PROJECT: every operation in steps/ and steps/forms must be ok, every one in steps/false refused with a reason. 4 at a time; JOBS=n changes that.
cd "$(dirname "$0")/.." || exit 2; export t P=.claude/skills/ripsolve/prove.sh J=$1; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
one() {
  n=${1//\//_}; $P "$J" "$1" "$t/$n" > "$t/$n.txt" 2>&1; rc=$?; first=$(sed -n 1p "$t/$n.txt" | cut -c1-200)
  case $1 in steps/false/*) grep "^false\|^gap .*: \(no rejection lemma\|not judged\|not covered\)" "$t/$n.txt" > "$t/$n.why" && { first=$(head -1 "$t/$n.why" | cut -c1-200); echo "refused $1: ${first#*:}"; return 0; };; *) [ $rc = 0 ] && { echo "$first ($1)"; return 0; };; esac
  echo "FAILED $1"; head -c 1500 "$t/$n.txt"; return 1
}
export -f one
# the first one alone: it compiles the shared modules, and says so once if they do not fit PROJECT
one steps/OracleAmmOp3.lean || exit 1
ls steps/*.lean steps/forms/*.lean steps/false/*.lean | grep -v '^steps/OracleAmmOp3.lean$' | xargs -P "${JOBS:-4}" -I{} bash -c 'one {}' && echo "all as expected"
