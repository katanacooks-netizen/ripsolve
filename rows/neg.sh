#!/bin/sh
# rows/neg.sh: change one thing in a statement at a time; Lean must reject the unchanged proof every time.
cd "$(dirname "$0")/.." && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
N=.state/neg; run() { systemd-run --user --scope -q -p MemoryMax=16G timeout 300 nice lean -j2 "$@"; }
t() { name=$1; shift; rm -rf $N; mkdir -p $N; cp rows/OpOutcome.lean $N/; export LEAN_PATH="$PWD/$N:$PWD/.state/priv"
  sed -i "$1" $N/OpOutcome.lean; [ "$name" != unchanged ] && cmp -s rows/OpOutcome.lean $N/OpOutcome.lean && { echo "$name: EDIT DID NOT APPLY"; return; }
  run -o $N/OpOutcome.olean $N/OpOutcome.lean >$N/log 2>&1 || { echo "$name: statement does not type-check"; return; }
  for f in OracleCompute OutcomeKit Instances Rows; do run -o $N/$f.olean rows/$f.lean >$N/log 2>&1 && ! grep -q sorry $N/log || { echo "$name: rejected in $f: $(grep -m1 error $N/log | cut -c1-150)"; return; }; done
  echo "$name: ACCEPTED"; }
t unchanged ''
t "gain rounded up" 's|else oiW \* dK / rW|else (oiW * dK + rW - 1) / rW|'
t "loss rounded down" 's|else (oiL \* dK + rL - 1) / rL|else oiL * dK / rL|'
t "same slot allowed" 's|^  pre.lastOracleSlot < slot ∧ 0 < (ixPrice|  pre.lastOracleSlot ≤ slot ∧ 0 < (ixPrice|'
t "budget without funding" 's|(priceDiff ix pre).toNat + (ixFunding ix).toNat ≤ moveCap|(priceDiff ix pre).toNat ≤ moveCap|'
t "signer not required" 's|x.signer 1 = true ∧ pre.oracleAuth|pre.oracleAuth|'
t "premium left out of the footprint" 's|Market.kShortOff, Market.premiumEwmaOff, |Market.kShortOff, |'
t "no open-interest limit" 's|(maxOi \* (ixPrice ix).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat|True|'
t "Op 14: stale one slot early" 's|pre.maxStaleness.toNat < slot.toNat|pre.maxStaleness.toNat ≤ slot.toNat|'
