history h.left = market.status != ACTIVE

promise startWindDown wasStale: old(market.status) == ACTIVE and sat_add(old(market.lastOracleSlot), old(market.maxStaleness)) < clock.slot
promise startWindDown onlyStatus: market.status == WINDDOWN and frame(market, status)
promise always neverActiveAgain: h.left ==> market.status != ACTIVE
promise always staleForever: h.left ==> sat_add(market.lastOracleSlot, market.maxStaleness) < clock.slot
