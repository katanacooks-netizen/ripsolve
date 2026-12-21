# x.f = value after the op, old(x.f) = value before it. Locals and arguments by name. a ==> b is implication.

ghost pool.locked = 0
update deposit pool.locked = nav + DEAD if old(pool.total) == 0 else old(pool.locked)

pred liveCash = (old(market.insurance) if old(pool.kind) == 0 else old(market.buffer)) if old(market.genuine) and old(market.id) == old(pool.marketId) else 0
pred paid = user.tokens - old(user.tokens)

invariant ledger: sum(receipt.shares if mine else 0) + pool.locked == pool.total
invariant dead: pool.locked >= DEAD or pool.total == 0 and pool.locked == 0

promise withdraw exact: paid == min(mulDiv(burn, liveCash, old(pool.total)), mulDiv(burn, old(receipt.exitCap), old(receipt.pending)) if old(pool.delay) > 0 else NOCAP)
promise withdraw nav: paid <= liveCash
promise withdraw auth: signed and owner == old(receipt.owner)
promise withdraw minpay: ixLen >= 17 ==> paid >= arg9
promise withdraw burns: receipt.shares == old(receipt.shares) - burn and pool.total == old(pool.total) - burn
promise always exitable: mine ==> receipt.shares <= pool.total
