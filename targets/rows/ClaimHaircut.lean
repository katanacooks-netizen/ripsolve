import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.ClaimHaircut
open Percolator.Core.Impl
/-- A share `c * num / den`, rounded down, loses at most the shortfall `den - num`, never exceeds `c`, and is all of `c` when nothing is short. -/
theorem single_winner_haircut_le {c num den : Nat} (hc : c ≤ den) (hnd : num ≤ den) :
    c - c * num / den ≤ den - num ∧
    c * num / den ≤ c ∧
    (num = den → c * num / den = c) := by ripsolve
/-- A successful claim (Op 17) from a resolved market pays a winner of `posPnl` at most `posPnl`, at most `den - num` less than that, and
all of it when the pool covers every winner. The payment is what capital gains and what the pool loses. -/
theorem claim_winner_haircut_le {lb posPnl num den pool totPnl dRes dCap cap slot pool' dRes' cap' dCap' totPnl' : UInt64}
    (h : (claimCompute ((lb, posPnl, num, den), (pool, totPnl, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', totPnl'))
    (hden : den ≠ 0) (hc : posPnl ≤ den) (hnd : num ≤ den) :
    let paid := cap'.toNat - cap.toNat
    paid = pool.toNat - pool'.toNat ∧ posPnl.toNat - paid ≤ den.toNat - num.toNat ∧ paid ≤ posPnl.toNat ∧ (num = den → paid = posPnl.toNat) := by ripsolve
end Percolator.Verify.ClaimHaircut
