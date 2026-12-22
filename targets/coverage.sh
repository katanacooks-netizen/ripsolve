#!/bin/bash
# targets/coverage.sh PROJECT [NAME..]: which operations of PROJECT can `#read_handler` read as they are? One line for each, and the total.
# ok: read, with the lemma that wrong account lists are rejected; read: without it; no: what stops the reader. For each operation the smallest number of accounts at which the reader does not run out of accounts. NAME: only these, such as Core_6.
cd "$(dirname "$0")/.." || exit 2; [ -n "$1" ] || { sed -n 2,3p "$0"; exit 2; }
P=$1; shift; . lean/project.sh "$P"; . lean/steps.sh
export LEAN_J=1 W=400 N=40 T=${T:-300}; export D; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
ops() { while read -r name module list; do for o in $list; do
  [ -z "$ONLY" ] || case " $ONLY " in *" ${name}_$o "*) ;; *) continue;; esac
  { echo "import Percolator.Verify.Ripsolve.Step"; echo "import Percolator.$module"
    echo "#read_cover 14 op $o := Percolator.${module%.Dispatch}.dispatch"; } > "$D/${name}_$o.lean"; echo "${name}_$o"
done; done; }
one() {
  r=$(sh lean/gen.sh "$D/$1.lean" | grep -v "^$" | sed 's/^.*\.lean:[0-9:]* *\(error\)*:* *//'); f=$(echo "$r" | grep -v "rc=0" | tr '\n' ' ' | tr -s ' ')
  case $f in *COVERED*) echo "ok   $1 ${f#*COVERED }";; *"READ with"*) echo "read $1 ${f#*READ }";; *) echo "no   $1 $f";; esac | cut -c1-210
}
export -f one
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
cat "$D/all"; echo "$(grep -c '^ok' "$D/all") of $(wc -l < "$D/all") operations are done: read, and every wrong account list is shown to be rejected. $(grep -c '^read' "$D/all") more are read without that."
