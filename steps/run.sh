#!/bin/sh
# steps/run.sh PROJECT: every operation in steps/ and steps/forms must be ok, every one in steps/false refused with a reason
cd "$(dirname "$0")/.."; bad=0; t=$(mktemp -d); trap 'rm -rf "$t"' EXIT; P=.claude/skills/ripsolve/prove.sh
for f in steps/*.lean steps/forms/*.lean; do o=$($P "$1" $f "$t/x.lean" | cut -c1-200) || { bad=1; echo "FAILED $f"; }; echo "$o" | head -1; done
for f in steps/false/*.lean; do $P "$1" $f "$t/x.lean" > "$t/o.txt"; grep -q "^false" "$t/o.txt" && echo "refused $f: $(sed -n 1p "$t/o.txt" | cut -d: -f2-)" || { bad=1; echo "NOT REFUSED $f"; cat "$t/o.txt"; }; done
exit $bad
