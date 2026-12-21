# Core Op 14 as dumped from the real Lean handler. The op itself is replaced by `ripsolve op14 import`; the layout
# names, init and the clock are written by hand.
mode bv
const ACTIVE = 0
const WINDDOWN = 1
const MAGIC_MARKET = 0x50544B4D

layout market 464:
    magic: u32 @ 0
    status: u8 @ 4
    lastOracleSlot: u64 @ 88
    maxStaleness: u64 @ 112

account marketAcct:
    size: u64
    ours: bool

account clock:
    slot: u64

init market.magic == MAGIC_MARKET and market.status == ACTIVE and market.lastOracleSlot <= clock.slot

env tick(slot: u64):
    require(slot >= clock.slot)
    clock.slot = slot

handler startWindDown = Percolator.Core.Impl.startWindDownHandler in Percolator.Core.Impl.Core
op startWindDown(ixLen: u64, writable0: bool):
    require((1 <= ixLen), 'instruction too short')
    require(writable0, '17179869184')
    require(marketAcct.ours, '77309411328')
    require((464 <= marketAcct.size), '17179869184')
    require(((market.w0 >> 0 & 4294967295) == 1347701581), '100')
    require((marketAcct.size == 464), '17179869184')
    require(((market.w0 >> 32 & 255) == 0), '101')
    age_7 = ((clock.slot - market.w88) if (market.w88 <= clock.slot) else 0)
    require((market.w112 < age_7), '105')
    new0 = ((market.w0 & 18446742978492891135) | 4294967296)
    market.w0 = new0
