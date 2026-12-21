history h.left = market.status != ACTIVE

promise startWindDown wasStale: old(market.status) == ACTIVE and sat_add(old(market.lastOracleSlot), old(market.maxStaleness)) < clock.slot
promise startWindDown onlyStatus: market.status == WINDDOWN and frame(market, status)
promise always neverActiveAgain: h.left ==> market.status != ACTIVE
promise always staleForever: h.left ==> sat_add(market.lastOracleSlot, market.maxStaleness) < clock.slot
# The other half: a valid call goes through, whoever sends it; a bad one changes nothing.
pred stale = sat_add(market.lastOracleSlot, market.maxStaleness) < clock.slot
succeeds startWindDown anyone: ixLen >= 1 and writable0 and marketAcct.ours and marketAcct.size == 464 and market.magic == MAGIC_MARKET and market.status == ACTIVE and stale
rejects startWindDown freshOrLeft: market.status != ACTIVE or not stale

# The promises themselves: hand-written Lean (here upstream's own text), proved about whole transactions of the real program.
link startWindDown Percolator.Core.dispatch Percolator.IxOp.startWindDown from Percolator.Verify.RefineWindDown by Percolator.Verify.PromiseCoreWindDownCranksFwd.windDown_refines S hl ⟨hi, ho⟩
lean startWindDown Percolator.Core.Audit.StartWindDownPermissionless from Percolator.Core.Audit.Core
lean startWindDown Percolator.Core.Audit.StartWindDownRejectsFresh from Percolator.Core.Audit.Core
