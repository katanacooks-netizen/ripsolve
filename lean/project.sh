#!/bin/bash
# . lean/project.sh PROJECT   (in the root of this clone) sets, for a compiled percolator-lean checkout:
#   LIB      its modules, with this clone's helper in place of its own when the two differ
#   THEIRS   its modules as they are; the proof is checked against these
#   RIPSOLVE_THEIRS   its helper, when that differs: the proof then brings along what is missing there
#   RIPSOLVE_DUMP_DIR   the compiled printer
helper=Percolator/Verify/Ripsolve
project=$(realpath "$1") lib=$(realpath "$1")/.lake/build/lib/lean packages=
[ -d "$lib/Percolator" ] || { echo "no compiled modules in $project: run lake build there"; exit 2; }
for p in "$project"/.lake/packages/*/.lake/build/lib/lean; do [ -d "$p" ] && packages=$packages:$p; done
export THEIRS=$lib$packages LIB=$lib$packages DIFFERS=0
[ -f "$lib/$helper.olean" ] && cmp -s "$project/$helper.lean" "lean/$helper.lean" || DIFFERS=1
[ $DIFFERS = 0 ] || export RIPSOLVE_THEIRS=$project/$helper.lean
# Runs in one clone go side by side. They share only this directory, one per key and built whole; the lock is held for that alone.
key="$DIFFERS $LIB $(stat -c %Y "$lib/Percolator" "$lib/Percolator/Verify" $([ $DIFFERS = 1 ] || echo "$lib/$helper.olean")) $(cat "lean/$helper.lean" lean/RipsolveDump.lean | sha256sum)"
export RIPSOLVE_DUMP_DIR=$PWD/.state/dump/$(printf %s "$key" | sha256sum | cut -c1-16)
dump=$RIPSOLVE_DUMP_DIR
[ $DIFFERS = 0 ] || LIB=$dump/lib$packages
# in_use DIR: this run and what it starts hold DIR until they end, so that the clean-up below leaves it alone
in_use() { local fd; mkdir -p "${1%/*}"; exec {fd}> "$1.lock"; flock -s $fd; [ ! -d "$1" ] || touch "$1"; }
in_use "$dump"
if [ ! -f "$dump/RipsolveDump.olean" ]; then
  mkdir -p "$dump"
  (
    flock 9
    [ -f "$dump/RipsolveDump.olean" ] && exit 0
    if [ $DIFFERS = 1 ]; then
      # links to all their modules but the helper
      rm -rf "$dump/lib"; mkdir -p "$dump/lib/Percolator/Verify"
      find "$lib" -maxdepth 1 -mindepth 1 ! -name Percolator -exec ln -s -t "$dump/lib" {} +
      find "$lib/Percolator" -maxdepth 1 -mindepth 1 ! -name Verify -exec ln -s -t "$dump/lib/Percolator" {} +
      find "$lib/Percolator/Verify" -maxdepth 1 -mindepth 1 ! -name 'Ripsolve.*' -exec ln -s -t "$dump/lib/Percolator/Verify" {} +
      r=$(GEN=$dump T=200 OUT=$dump/lib/$helper.olean sh lean/gen.sh lean/$helper.lean x)
      case $r in *"rc=0"*) ;; *) echo "this clone's helper does not compile with $project:"; echo "$r"; exit 2;; esac
    fi
    r=$(GEN=$dump OUT=$dump/part.$$ sh lean/gen.sh lean/RipsolveDump.lean RipsolveDump.olean)
    case $r in *"rc=0"*) mv "$dump/part.$$" "$dump/RipsolveDump.olean";; *) echo "$r"; exit 2;; esac
  ) 9> .state/prove.lock || exit 2
fi
# what killed runs left behind
for d in .state/run/*/; do [ -d "$d" ] || continue; p=${d#.state/run/}; [ -d "/proc/${p%%-*}" ] || rm -rf "$d" || true; done
# of the compiled folders, keep the three used last of each kind, and those in use
for kind in '[0-9a-f]*' 'step-*'; do
  { ls -dt .state/dump/$kind/ 2>/dev/null || true; } | tail -n +4 | while read -r d; do d=${d%/}; flock -n "$d.lock" rm -rf "$d" || true; done
done
find .state/scripts .state/dumps -type f -mtime +14 -delete 2>/dev/null || true
