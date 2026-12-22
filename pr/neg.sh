#!/bin/sh
# pr/neg.sh   change one thing in Audit/OpOutcome.lean at a time; Lean must reject the unchanged proofs every time.
# Uses our own 985b2dc copy, so it also works during a strict build. Work folder: .state/prneg.
cd "$(dirname "$0")/.." && export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
N=$PWD/.state/prneg; [ -e "$N" ] || cp -rs "$PWD/.state/priv" "$N"; export LEAN_PATH=$N; cp -f .state/prpriv/Percolator/Verify/Ripsolve.olean $N/Percolator/Verify/; A=pr/Percolator/Audit/OpOutcome.lean
run() { systemd-run --user --scope -q -p MemoryMax=16G timeout 300 nice lean -j3 "$@"; }
t() { name=$1; sed "$2" $A > $N/T.lean; [ "$name" != unchanged ] && cmp -s $A $N/T.lean && { echo "$name: EDIT DID NOT APPLY"; return; }
  run -o $N/Percolator/Audit/OpOutcome.olean $N/T.lean >$N/log 2>&1 || { echo "$name: statement does not type-check"; return; }
  for f in OpOutcomeWords OpOutcomeKit OpOutcomeOracleCompute OpOutcomeOracleGenerated OpOutcomeOracleRules OpOutcomeInstances; do
    run -o $N/Percolator/Core/Proofs/$f.olean pr/Percolator/Core/Proofs/$f.lean >$N/log 2>&1 && ! grep -q sorry $N/log || { echo "$name: rejected in $f: $(grep -m1 error $N/log | cut -c1-130)"; return; }
  done; echo "$name: ACCEPTED"; }
t unchanged ''
t "gain rounded up" 's|else oi.toNat \* dK / raw.toNat|else (oi.toNat * dK + raw.toNat - 1) / raw.toNat|'
t "loss rounded down" 's|else (oi.toNat \* dK + raw.toNat - 1) / raw.toNat|else oi.toNat * dK / raw.toNat|'
t "same slot allowed" 's|later : pre.lastOracleSlot < slot|later : pre.lastOracleSlot ≤ slot|'
t "budget without funding" 's|(priceMove ix pre).natAbs + (ixFunding ix).toNat ≤ moveCap|(priceMove ix pre).natAbs ≤ moveCap|'
t "signer not required" 's|x.signer 1 = true ∧ pre.oracleAuth|pre.oracleAuth|'
t "premium left out of the footprint" 's|Market.kShortOff, Market.premiumEwmaOff, |Market.kShortOff, |'
t "no open-interest limit" 's|POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat|POS_SCALE.toNat ≤ 2 ^ 200|'
t "Op 14: stale one slot early" 's|pre.maxStaleness.toNat < slot.toNat|pre.maxStaleness.toNat ≤ slot.toNat|'
t "funding goes to the other side" 's|if ixSign ix = 0 then priceMove|if ixSign ix ≠ 0 then priceMove|'
