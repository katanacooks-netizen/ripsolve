#!/bin/bash
# . lean/steps.sh   (after lean/project.sh) adds this clone's modules for whole operations to LIB. MISSING: those that PROJECT
# lacks or has in another version. PROJECT is only read: Verify/Ripsolve/ is a directory of our own here, never a link into it.
steps="Statement Rules Reader Leaves Step" from=${LIB%%:*} MISSING=
[ -e "$from/Percolator/Audit/ExitStep.olean" ] || { echo "in $project: lake build Percolator.Audit.ExitStep"; exit 2; }
for m in "" $steps; do f=$helper${m:+/$m}.lean; cmp -s "$project/$f" "lean/$f" || MISSING="$MISSING $f"; done
key="$RIPSOLVE_DUMP_DIR $(stat -L -c %Y "$from/Percolator/Audit/ExitStep.olean") $(cat lean/$helper/*.lean lean/Why.lean | sha256sum)"
own=$PWD/.state/dump/step-$(printf %s "$key" | sha256sum | cut -c1-16)
in_use "$own"
[ ! -f "$own.failed" ] || { cat "$own.failed"; exit 2; }
if [ ! -d "$own" ]; then
  (
    flock 9
    [ -d "$own" ] && exit 0
    new=$own.part; rm -rf "$new"; mkdir -p "$new/$helper"
    find "$from" -maxdepth 1 -mindepth 1 ! -name Percolator -exec ln -s -t "$new" {} +
    find "$from/Percolator" -maxdepth 1 -mindepth 1 ! -name Verify -exec ln -s -t "$new/Percolator" {} +
    find "$from/Percolator/Verify" -maxdepth 1 -mindepth 1 ! -name Ripsolve -exec ln -s -t "$new/Percolator/Verify" {} +
    for m in $(printf "$helper/%s " $steps) Why; do
      r=$(LIB=$new:$LIB GEN=$RIPSOLVE_DUMP_DIR T=300 OUT=$new/$m.olean sh lean/gen.sh lean/$m.lean x)
      case $r in *"rc=0"*) ;; *)
        # the same answer next time, until something that this depends on changes
        if [ "$project/Percolator/Audit/ExitStep.lean" -nt "$from/Percolator/Audit/ExitStep.olean" ]; then echo "Percolator.Audit.ExitStep in PROJECT is not up to date: run lake build Percolator.Audit.ExitStep there"
        else echo "lean/$m.lean does not fit $project: $(echo "$r" | grep -m1 error | sed 's/.*error[^:]*: *//' | cut -c1-200)"; fi | tee "$own.failed"
        case $r in *"rc=124"*) rm -f "$own.failed";; esac # only out of time
        rm -rf "$new"; exit 2;; esac
    done
    mv "$new" "$own"
  ) 9> .state/prove.lock || exit 2
fi
export LIB=$own:$LIB GEN=$RIPSOLVE_DUMP_DIR
