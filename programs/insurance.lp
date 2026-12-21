# Insurance module, hand-transcribed from Percolator/InsuranceModule.lean @ c3e1c96.
# Python syntax, not Python semantics: every value is an unsigned bounded integer, bool or key.
#   a + b / a - b     raw UInt64 arithmetic: creates a "no wrap" proof goal
#   checked_add(a,b)  reverts on overflow          sat_add(a,b)  saturates
#   mulDiv(a,b,d)     floor(a*b/d); reverts when d = 0 or the quotient exceeds u64
const DEAD = 1000                 # DEAD_INS_SHARES
const LIVE = 1                    # magic "INSR"; 0 = never initialised
const CLOSED = 2                  # magic "DEAD"
const NOCAP = 18446744073709551615

account pool:
    key: key
    kind: u8                      # 0 = insurance, otherwise buffer
    core: key
    market: key
    cooldown: u64
    delay: u64
    marketId: u64
    total: u64

account market:                   # the account passed in slot `mkt`
    key: key
    genuine: bool                 # owned by Core, right size, right magic
    active: bool
    id: u64
    insurance: u64
    fronted: u64
    buffer: u64

account user:
    tokens: u64                   # balance of the token account paid by a withdraw

account clock:
    slot: u64

accounts receipt:                 # many; every op touches one of them
    magic: u8
    pool: key
    owner: key
    shares: u64
    depositSlot: u64
    startSlot: u64
    minShares: u64
    pending: u64
    requestSlot: u64
    unlock: u64
    exitCap: u64

pred mine = receipt.magic == LIVE and receipt.pool == pool.key

init pool.total == 0
init not mine

# Core Op 9 / Op 25. The raw "-" makes the CALLER prove amount <= cash.
contract core_withdraw(amount):
    if pool.kind == 0:
        market.insurance = market.insurance - amount
    else:
        market.buffer = market.buffer - amount
    user.tokens = checked_add(user.tokens, amount)

# Core Op 8 / Op 24.
contract core_deposit(amount):
    if pool.kind == 0:
        market.insurance = checked_add(market.insurance, amount)
    else:
        market.buffer = checked_add(market.buffer, amount)

op deposit(owner: key, signed: bool, receiptSigned: bool, ixLen: u64, amount: u64, arg9: u64):
    require(ixLen == 9 or ixLen >= 17)
    require(signed)
    require(amount > 0)
    minShares = arg9 if ixLen >= 17 else 0
    require(market.key == pool.market)
    require(market.genuine)
    require(market.id == pool.marketId)
    require(market.active)
    if pool.kind == 0:
        require(market.fronted == 0)
        nav = market.insurance
    else:
        nav = market.buffer
    if pool.total == 0:
        require(amount > DEAD)
        minted = amount - DEAD
        newTotal = checked_add(nav, amount)
    else:
        require(nav > 0)
        minted = mulDiv(amount, pool.total, nav)
        require(minted > 0)
        newTotal = checked_add(pool.total, minted)
    require(minted >= minShares)
    if receipt.magic == 0:
        require(receiptSigned)
        receipt.magic = LIVE
        receipt.pool = pool.key
        receipt.owner = owner
        receipt.shares = 0
        receipt.minShares = 0
        receipt.pending = 0
        receipt.requestSlot = 0
        receipt.unlock = 0
        receipt.exitCap = 0
    else:
        require(receipt.magic == LIVE)
        require(receipt.pool == pool.key)
        require(receipt.owner == owner)
    oldSh = receipt.shares
    oldMin = receipt.minShares
    newSh = checked_add(oldSh, minted)
    pool.total = newTotal
    receipt.shares = newSh
    receipt.depositSlot = clock.slot
    receipt.startSlot = clock.slot
    receipt.minShares = newSh if oldSh == 0 else min(oldMin, newSh)
    core_deposit(amount)

op withdraw(owner: key, signed: bool, ixLen: u64, burn: u64, arg9: u64):
    require(signed)
    require(receipt.magic == LIVE)
    require(receipt.pool == pool.key)
    require(receipt.owner == owner)
    require(market.key == pool.market)
    require(ixLen == 9 or ixLen >= 17)
    minPayout = arg9 if ixLen >= 17 else 0
    require(burn > 0)
    require(receipt.shares <= pool.total)
    require(burn <= receipt.shares)
    require(pool.total > 0)
    cash = (market.insurance if pool.kind == 0 else market.buffer) if market.genuine and market.id == pool.marketId else 0
    if pool.cooldown > 0:
        require(clock.slot >= checked_add(receipt.depositSlot, pool.cooldown))
    if pool.delay > 0:
        require(receipt.pending > 0)
        require(burn <= receipt.pending)
        require(clock.slot >= receipt.unlock)
        cap = mulDiv(burn, receipt.exitCap, receipt.pending)
    else:
        cap = NOCAP
    live = mulDiv(burn, cash, pool.total)
    payout = min(live, cap)
    require(payout >= minPayout)
    newSh = receipt.shares - burn
    pool.total = pool.total - burn
    receipt.shares = newSh
    receipt.minShares = 0 if newSh == 0 else min(receipt.minShares, newSh)
    if pool.delay > 0:
        receipt.pending = receipt.pending - burn
        receipt.exitCap = 0 if receipt.pending == 0 else receipt.exitCap - cap
        if receipt.pending == 0:
            receipt.requestSlot = 0
            receipt.unlock = 0
    if payout > 0:
        core_withdraw(payout)

op request(owner: key, signed: bool, req: u64):
    require(signed)
    require(receipt.magic == LIVE)
    require(receipt.pool == pool.key)
    require(receipt.owner == owner)
    require(req > 0)
    require(pool.delay > 0)
    require(market.key == pool.market)
    require(pool.total > 0)
    require(req <= receipt.shares)
    require(receipt.pending == 0)
    nav = (sat_add(market.insurance, market.fronted) if pool.kind == 0 else market.buffer) if market.genuine and market.id == pool.marketId else 0
    capPayout = mulDiv(req, nav, pool.total)
    receipt.unlock = checked_add(clock.slot, pool.delay)
    receipt.pending = req
    receipt.requestSlot = clock.slot
    receipt.exitCap = capPayout

op cancel(owner: key, signed: bool):
    require(signed)
    require(receipt.magic == LIVE)
    require(receipt.owner == owner)
    receipt.pending = 0
    receipt.requestSlot = 0
    receipt.unlock = 0
    receipt.exitCap = 0
    receipt.startSlot = clock.slot

op close(owner: key, signed: bool):
    require(signed)
    require(receipt.magic == LIVE)
    require(receipt.owner == owner)
    require(receipt.shares == 0)
    receipt.magic = CLOSED
    receipt.pool = 0
    receipt.owner = 0
    receipt.depositSlot = 0
    receipt.startSlot = 0
    receipt.minShares = 0
    receipt.pending = 0
    receipt.requestSlot = 0
    receipt.unlock = 0
    receipt.exitCap = 0

# Everything the module does not control: Core moves cash, a market is closed or re-created, time passes.
env world(genuine: bool, active: bool, id: u64, insurance: u64, fronted: u64, buffer: u64, tokens: u64, slot: u64):
    require(slot >= clock.slot)
    market.genuine = genuine
    market.active = active
    market.id = id
    market.insurance = insurance
    market.fronted = fronted
    market.buffer = buffer
    user.tokens = tokens
    clock.slot = slot
