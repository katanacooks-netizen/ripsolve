#!/bin/bash
# targets/coverage.sh PROJECT [NAME..]: which operations of PROJECT can `#read_handler` read as they are? One line for each, and the total.
# ok: read, with the lemma that wrong account lists are rejected; read: without it; no: what stops the reader. For each operation the smallest number of accounts at which the reader does not run out of accounts. NAME: only these, such as Core_6.
cd "$(dirname "$0")/.." || exit 2; [ -n "$1" ] || { sed -n 2,3p "$0"; exit 2; }
P=$1; shift; . lean/project.sh "$P"; . lean/steps.sh
export LC_ALL=C.UTF-8 LEAN_J=1 W=400 N=40 T=${T:-300}; export D; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
ops() { while read -r name module list; do for o in $list; do
  [ -z "$ONLY" ] || case " $ONLY " in *" ${name}_$o "*) ;; *) continue;; esac
  { echo "import Percolator.Verify.Ripsolve.Step"; echo "import Percolator.$module"
    echo "#read_cover 14 op $o := Percolator.${module%.Dispatch}.dispatch"; } > "$D/${name}_$o.lean"; echo "${name}_$o"
done; done; }
# an operation that differs by account count or by a field: every case in its file must be read with the lemma, and the cases must leave nothing out
cases() { case $1 in Core_22) echo CoreOp22;; Inc_4) echo IncentivesOp4;; Inc_8) echo IncentivesOp8;; esac; }
one() {
  c=$(cases "$1"); if [ -n "$c" ]; then
    perl -0pe 's/^theorem \S+ : CaseStepIff.*?\(by ripsolve\)//msg' "steps/$c.lean" > "$D/$1.lean"
    r=$(sh lean/gen.sh "$D/$1.lean"); case $r in *"NO refusal"*|*error*) echo "no   $1 in cases: $(echo "$r" | grep -m1 'NO refusal\|error' | cut -c1-180)";; *" rc=0 "*) echo "ok   $1 in $(grep -c '^#read_handler' "$D/$1.lean") cases (steps/$c.lean)";; *) echo "no   $1 in cases: did not finish";; esac; return
  fi
  r=$(sh lean/gen.sh "$D/$1.lean" | grep -v "^$" | sed 's/^.*\.lean:[0-9:]* *\(error\)*:* *//'); f=$(echo "$r" | grep -v "rc=0" | tr '\n' ' ' | tr -s ' ')
  case $f in *COVERED*) f="ok   $1 ${f#*COVERED }";; *"READ with"*) f="read $1 ${f#*READ }";; *) f="no   $1 $f";; esac
  echo "${f:0:210}" # by characters: half of one at the end would join two lines
}
export -f one cases
ONLY="$*"; ops << 'L' | xargs -P "${JOBS:-4}" -I{} bash -c 'one {}' | sort -V > "$D/all"
Core Core.Dispatch 0 2 4 5 6 7 8 9 10 11 12 13 14 16 17 19 21 22 23 24 25
Ewma EwmaOracle 0 1 2
Gov GovernanceModule 0 1 2 3 4 5 6 7 8 9 10
Inc IncentivesModule 0 1 2 3 4 5 6 7 8
Ins InsuranceModule 0 1 2 3 4 5
Limit LimitMatcher 0 1 2 3 4 5
Prop Matcher 0 1 2
Adapter OracleAdapter 0 1
Amm OracleAmmMatcher 0 2 3 4
Vault PercolatorVault 0 1 2 3 4 5 6 7 8 9
Reward RewardModule 0 1 2 3 4
L
cat "$D/all"
echo; echo "What stops the reader first, by size of the group (there can be more behind it):"
grep '^no' "$D/all" | while read -r _ op why; do
  case $why in
    *'(pointer): p') g="lost pointer p";;
    *__do_jp*) g="join point __do_jp";;
    *Loop*) g="loop";;
    *'(header field)'*) g="header field: $(echo "$why" | grep -o 'acc[A-Z][A-Za-z]*Offset\|ownerPtr' | head -1)";;
    *sysGetClock*) g="sysGetClock p";;
    *'cannot read this ('*) g=${why#*cannot read this (}; g=${g%%)*};;
    *) g=${why%%,*};;
  esac; printf '%s\t%s\n' "$g" "$op"
done | awk -F'\t' '{n[$1]++; o[$1]=o[$1]" "$2} END {for (g in n) printf "%3d  %s:%s\n", n[g], g, o[g]}' | sort -rn
echo "$(grep -c '^ok' "$D/all") of $(wc -l < "$D/all") usable, $(grep -c '^read' "$D/all") more read without rejection lemma"
