import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.SimpleOpsDsl
namespace Percolator.Verify.ResolveWinnerHaircut
open Percolator Percolator.Core.Impl
/-- Resolving a market whose legs are all closed (Op 16): if the pool plus an uncovered loss `U` covers every winner and all fronted
insurance, then the payout rate leaves at most `U` of the winners' total profit uncovered; with `U = 0` it covers all of it and nothing is
still fronted. Each claim (Op 17) also rounds down, so winners can lose slightly more; that rounding is in `resolved_claims_solvent`. -/
theorem resolve_winner_haircut_bound {w0 pool totPnl slot insFronted w0' num : UInt64} {ins buf rew tRes tIns tBuf tRew : UInt64}
    {hasIns hasRew hasBuf : Bool} {pool' ins' buf' rew' tRes' tIns' tBuf' tRew' : UInt64} {U : Nat}
    (h : (resolveMarketHandler.compute (w0, pool, totPnl, (pool, ins, buf, rew), (tRes, tIns, tBuf, tRew), hasIns, hasRew, hasBuf) slot).eval =
      .ok (w0', num, (pool', ins', buf', rew'), (tRes', tIns', tBuf', tRew')))
    (inv : (totPnl.toNat + insFronted.toNat) * (POS_SCALE * K_SCALE).toNat ≤ (pool.toNat + U) * (POS_SCALE * K_SCALE).toNat) (mutex : pool = 0 ∨ insFronted = 0) :
    totPnl.toNat - num.toNat + insFronted.toNat ≤ U ∧ num.toNat ≤ totPnl.toNat ∧ (U = 0 → num = totPnl ∧ insFronted = 0) := by ripsolve
end Percolator.Verify.ResolveWinnerHaircut
