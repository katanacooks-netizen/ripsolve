# Core Op 14 (startWindDown) and Op 4 (updateOracle), hand copied from Percolator/Core/Impl/Core.lean:51-72 and
# Impl/AdminOpsDsl.lean:24-102 @ dcd2a488. UInt64 arithmetic wraps exactly as in Lean (mode bv).
mode bv
const MAGIC_MARKET = 0x50544B4D
const ACTIVE = 0
const WINDDOWN = 1
const RESOLVED = 2
const MARKET_SIZE = 464
const MAX_PRICE = 1000000000000
const MAX_MKT_NOTIONAL = 100000000000000000
const BPS_DEN = 10000
const K_SCALE = 10000
const POS_SCALE = 1000000
const SLOTS_PER_8H = 72000
const PREM_ZERO = 0x4000000000000000
const MASK32 = 0xFFFFFFFF
const STATUS_CLEAR = 0xFFFFFF00FFFFFFFF
const STATUS_SET = 0x100000000

layout market 464:
    magic: u32 @ 0
    status: u8 @ 4
    maxFrontBps: u16 @ 6
    marketId: u64 @ 8
    dex: pubkey @ 16
    oracleAuth: pubkey @ 48
    markPrice: u64 @ 80
    lastOracleSlot: u64 @ 88
    maxStaleness: u64 @ 112
    maxMoveBps: u64 @ 160
    oiLong: u64 @ 208
    oiShort: u64 @ 216
    rawBasisLong: u64 @ 224
    rawBasisShort: u64 @ 232
    kLong: u64 @ 256
    kShort: u64 @ 264
    fundingCfg: u64 @ 344
    premiumEwma: u64 @ 352

account marketAcct:
    size: u64                     # data length of the market account
    ours: bool                    # owner == program id

account clock:
    slot: u64

# A market fresh from CreateMarket (Audit: CreateMarketInitAndDexId): right account, ACTIVE, oracle just set.
init market.magic == MAGIC_MARKET and market.status == ACTIVE
init marketAcct.size == MARKET_SIZE and marketAcct.ours
init market.lastOracleSlot == clock.slot

contract marketSpec(writable0: bool):
    require(writable0, 'invalidAccountData')
    require(marketAcct.ours, 'illegalOwner')
    require(marketAcct.size >= MARKET_SIZE, 'invalidAccountData')
    require(market.magic == MAGIC_MARKET, 'invalidMagic')

op startWindDown(ixLen: u64, writable0: bool):
    require(ixLen >= 1, 'invalidInstructionData')   # missing in the first hand copy; found by `ripsolve core diff`
    marketSpec(writable0)
    require(marketAcct.size == MARKET_SIZE, 'invalidAccountData')
    require(market.status == ACTIVE, 'invalidStatus')
    w0 = market.w0
    last = market.lastOracleSlot
    limit = market.maxStaleness
    age = clock.slot - last if clock.slot >= last else 0
    require(age > limit, 'oracleNotStale')
    market.w0 = w0 & STATUS_CLEAR | STATUS_SET

op updateOracle(writable0: bool, signer1: bool, k0: u64, k1: u64, k2: u64, k3: u64, newP: u64, sign: u8, fE6: u64):
    marketSpec(writable0)
    require(signer1, 'missingRequiredSignature')
    require(marketAcct.size == MARKET_SIZE, 'invalidAccountData')
    require(market.status == ACTIVE, 'invalidStatus')
    require(market.w48 == k0 and market.w56 == k1 and market.w64 == k2 and market.w72 == k3, 'unauthorized')
    curS = clock.slot
    lastS = market.lastOracleSlot
    oldP = market.markPrice
    rawMax = market.maxMoveBps
    fCfg = market.fundingCfg
    oiL = market.oiLong
    oiS = market.oiShort
    rL = market.rawBasisLong
    rS = market.rawBasisShort
    kL = market.kLong
    kS = market.kShort
    prem = market.premiumEwma
    require(curS > lastS, 'oracleSameSlot')
    require(newP > 0 and newP <= MAX_PRICE, 'invalidParams')
    diff = newP - oldP if newP >= oldP else oldP - newP
    isEmpty = oiL == 0 and oiS == 0 and rL == 0 and rS == 0
    if isEmpty:
        require(sign == 0 and fE6 == 0, 'oracleClamp')
    else:
        effMax = rawMax >> 1 if curS == lastS + 1 and rawMax > 1 else rawMax
        maxA = mulDiv(oldP, effMax, BPS_DEN)
        require(diff <= maxA, 'oracleClamp')
        if fCfg == 0:
            require(sign == 0 and fE6 == 0, 'oracleClamp')
        else:
            remB = maxA - diff
            dt = curS - lastS
            dtC = dt if dt < SLOTS_PER_8H * 10 else SLOTS_PER_8H * 10
            if dtC == 0 or remB == 0:
                maxFD = 0
            else:
                maxFD = mulDiv(oldP, (fCfg >> 32 & 0xFFFF) * 100 * dtC, POS_SCALE * SLOTS_PER_8H)
            require(sign <= 1 and fE6 <= (maxFD if maxFD < remB else remB), 'oracleClamp')
    maxOi = oiL if oiL > oiS else oiS
    if maxOi > 0:
        require(mulDivCeil(maxOi, newP, POS_SCALE) <= MAX_MKT_NOTIONAL, 'oiLimitExceeded')
    netLong = (fE6 == 0 or sign != 0 or diff >= fE6) if newP > oldP else ((fE6 != 0 and sign != 0 and diff < fE6) if oldP > newP else sign != 0)
    up = diff if fE6 == 0 else (diff + fE6 if sign != 0 else (diff - fE6 if diff >= fE6 else fE6 - diff))
    dn = diff if fE6 == 0 else (diff + fE6 if sign == 0 else (diff - fE6 if diff >= fE6 else fE6 - diff))
    netDelta = up if newP > oldP else (dn if oldP > newP else fE6)
    oiW = oiL if netLong else oiS
    rW = rL if netLong else rS
    oiLs = oiS if netLong else oiL
    rLs = rS if netLong else rL
    if netDelta > 0:
        dK = checked_mul(netDelta, K_SCALE)
    else:
        dK = 0
    if netDelta == 0:
        g = 0
    else:
        if rW == 0 or oiW >= rW:
            g = dK
        else:
            g = mulDiv(oiW, dK, rW)
    if netDelta == 0:
        l = 0
    else:
        if rLs == 0:
            l = dK
        else:
            l = mulDivCeil(oiLs, dK, rLs)
    if netLong:
        kL2 = checked_add(kL, g)
    else:
        kL2 = checked_sub(kL, l)
    if netLong:
        kS2 = checked_sub(kS, l)
    else:
        kS2 = checked_add(kS, g)
    slots = fCfg >> 48 & 0xFFFF
    dtp = curS - lastS
    premA = PREM_ZERO + (prem - PREM_ZERO) * (slots - dtp) // slots
    premB = PREM_ZERO - (PREM_ZERO - prem) * (slots - dtp) // slots
    prem2 = PREM_ZERO if isEmpty else (prem if slots == 0 or dtp == 0 else (PREM_ZERO if dtp >= slots or prem == 0 else (premA if prem >= PREM_ZERO else premB)))
    market.lastOracleSlot = curS
    market.markPrice = newP
    market.premiumEwma = prem2
    market.kShort = kS2
    market.kLong = kL2

# The clock sysvar only moves forward.
env tick(slot: u64):
    require(slot >= clock.slot)
    clock.slot = slot
