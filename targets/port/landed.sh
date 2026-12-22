#!/bin/bash
# targets/port/landed.sh PROJECT..: port.sh on real ports, each against the last commit BEFORE it. Run it before every push that changes
# PortEq.lean, PortEqWhole.lean, port.py or port.sh. Exit code 1 if a handler that was proved once is not proved now. PROJECT is only read;
# a port that it does not have (or has not compiled) is skipped, so give the projects that together have all of them.
cd "$(dirname "$0")/../.." || exit 2; [ -n "$1" ] || { sed -n 2,4p "$0"; exit 2; }
d=$(mktemp -d); trap 'rm -rf "$d"' EXIT; bad=0; declare -A seen
while read -r rev file handlers; do
  for p in "$@"; do
    git -C "$p" cat-file -e "$rev:$file" 2>/dev/null || continue
    .claude/skills/ripsolve/port.sh "$p" "$rev" "$file" "$d/Out.lean" $handlers > "$d/said" 2>&1; code=$?
    for h in $handlers; do
      if grep -qx "same $h" "$d/said" && { [ $code = 0 ] || [ $code = 3 ] || [ $code = 4 ]; }; then echo "same $h"; seen[$file:$h]=1
      elif grep -q "^unchanged $h:" "$d/said"; then :
      elif grep -q "^open $h:" "$d/said"; then echo "WAS PROVED BEFORE: $(grep -A9 "^open $h:" "$d/said" | cut -c1-200)"; seen[$file:$h]=1; bad=1
      else echo "no answer for $h in $p: $(head -c 300 "$d/said")"; bad=1; fi
    done
    [ -z "${seen[$file:${handlers%% *}]}" ] || break
  done
  for h in $handlers; do [ -n "${seen[$file:$h]}" ] || { echo "SKIPPED $h: its port is in none of the projects"; skipped=1; }; done
done << 'L'
08f9fd0 Percolator/RewardModule.lean handleStartEpoch handleSettleEpoch handleInitReward handleClaimQuote handleSubmitBid
9a3309e Percolator/EwmaOracle.lean handleInitEwmaOracle handleCrank handleTriggerSettle
6c7e6f08 Percolator/OracleAdapter.lean handleInitAdapter handleCrank
9a3309e6 Percolator/Matcher.lean handleInitPropAmm handleUpdatePropAmm handlePropAmmQuote
L
[ $bad = 0 ] && echo "landed: every port that is here is still proved${skipped:+, some were skipped}"; exit $bad
