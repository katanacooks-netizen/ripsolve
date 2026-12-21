# Promises only. x.f = value after the op, old(x.f) = before. "always" promises speak about every reachable state.
pred liveCash = (old(market.insurance) if old(pool.kind) == 0 else old(market.buffer)) if old(market.genuine) and old(market.id) == old(pool.marketId) else 0
pred paid = user.tokens - old(user.tokens)
pred shares = sum(receipt.shares if mine else 0)

# Shares always add up: an op moves the pool total by exactly what it moves the receipts; the first deposit
# locks nav + DEAD; and the receipts never claim more than the pool total.
promise deposit addUp: pool.total - shares == (nav + DEAD if old(pool.total) == 0 else old(pool.total) - old(shares))
promise withdraw addUp: pool.total - shares == old(pool.total) - old(shares)
promise request addUp: pool.total - shares == old(pool.total) - old(shares)
promise cancel addUp: pool.total - shares == old(pool.total) - old(shares)
promise close addUp: pool.total - shares == old(pool.total) - old(shares)
promise always covered: shares <= pool.total
promise always deadLocked: pool.total > 0 ==> pool.total - shares >= DEAD

promise withdraw exact: paid == min(mulDiv(burn, liveCash, old(pool.total)), mulDiv(burn, old(receipt.exitCap), old(receipt.pending)) if old(pool.delay) > 0 else NOCAP)
promise withdraw underNav: paid <= liveCash
promise withdraw ownerOnly: signed and owner == old(receipt.owner)
promise withdraw minPayout: ixLen >= 17 ==> paid >= arg9
promise always canExit: mine ==> receipt.shares <= pool.total
