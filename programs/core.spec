# Promises for Op 14 (a) (b) (c), then two about Op 14 and Op 4 together. x.f after, old(x.f) before.
history h.left = market.status != ACTIVE
history h.updated after updateOracle

promise startWindDown wasStale: old(market.status) == ACTIVE and sat_add(old(market.lastOracleSlot), old(market.maxStaleness)) < clock.slot
promise startWindDown onlyStatus: market.status == WINDDOWN and frame(market, status)
promise always neverActiveAgain: h.left ==> market.status != ACTIVE
promise always staleForever: h.left ==> sat_add(market.lastOracleSlot, market.maxStaleness) < clock.slot
# Deliberately false:
promise always updatedNeverWinds: h.updated ==> market.status != WINDDOWN
