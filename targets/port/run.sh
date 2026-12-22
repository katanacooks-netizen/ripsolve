#!/bin/bash
# targets/port/run.sh [PROJECT]: port.sh on Old.lean (committed) against New.lean (the working file). Each `same_` must be proved, each `open_`
# must stay open with the lines that differ. PROJECT only lends its compiled lean-svm and is not written to.
cd "$(dirname "$0")/../.." || exit 2
project=$(realpath "${1:-/home/ubuntu/build-tree/iss-354}") root=$PWD; d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
f=Percolator/Tiny.lean lib=.lake/build/lib/lean; mkdir -p "$d/Percolator" "$d/$lib/Percolator"; ln -s "$project/.lake/packages" "$d/.lake/packages"; cp "$project/lean-toolchain" "$d/"
cp targets/port/Old.lean "$d/$f"; cd "$d"; git init -q . && git add $f && git -c user.name=t -c user.email=t commit -qm old; cp "$root/targets/port/New.lean" $f
LEAN_PATH=$(printf %s: "$d"/.lake/packages/*/.lake/build/lib/lean) "$(elan which lean)" -j1 -o $lib/${f%.lean}.olean $f || exit 2
names=$(grep -oE '^def (same|open|idle)_\w+' "$root/targets/port/Old.lean" | cut -d' ' -f2)
"$root/.claude/skills/ripsolve/port.sh" "$d" HEAD $f "$d/Out.lean" $names > said; code=$?; bad=0
for n in $names; do
  case $n in idle_*) grep -q "^unchanged $n: " said || { echo "NOT SAID TO BE UNCHANGED $n"; bad=1; };; open_helper*|open_constant|open_errorCode|open_notation) grep -qE "^open $n: (helper Percolator.Tiny.(checked|OFFSET|Err.bad)|notation \"FIELD\") changed since REV" said || { echo "CHANGED HELPER NOT NAMED $n"; bad=1; };; same_*) grep -qx "same $n" said || { echo "NOT PROVED $n"; bad=1; };; *) grep -q "^open $n: first difference" said || { echo "NOT REFUSED $n"; bad=1; };; esac
done
# the message shows the change itself
awk '/^open open_droppedCheck/{p=1;next} /^(open|same) /{p=0} p' said | grep -q "= 1\|== 1" || { echo "the dropped check is not in the message"; bad=1; }
[ $code = 4 ] || { echo "exit code $code, not 4"; bad=1; }
[ $bad = 0 ] && echo "port: all as expected" || cat said; exit $bad
