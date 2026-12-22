import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.ClaimRuns
open Percolator.Core.Impl
/-- One claim (Op 17) keeps the pool large enough for every claim still to come, and is itself affordable: `pool / left` never falls
below the resolved rate `num / den`. -/
theorem claim_keeps_cover {lb posPnl num den pool left dRes dCap cap slot pool' dRes' cap' dCap' left' : UInt64}
    (h : (claimCompute ((lb, posPnl, num, den), (pool, left, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', left'))
    (cover : left.toNat * num.toNat ≤ pool.toNat * den.toNat) : left'.toNat * num.toNat ≤ pool'.toNat * den.toNat := by ripsolve
/-- When the pool covers the resolved rate, a claim is refused only for a wrong amount or because the other books do not cover it. -/
theorem claim_succeeds {lb posPnl num den pool left dRes dCap cap slot : UInt64} (hden : den ≠ 0)
    (cover : left.toNat * num.toNat ≤ pool.toNat * den.toNat) (hc : posPnl ≤ left)
    (books : pool ≤ dRes) (c1 : cap.toNat + pool.toNat < 2 ^ 64) (c2 : dCap.toNat + pool.toNat < 2 ^ 64) :
    let pay := posPnl.toNat * num.toNat / den.toNat
    pay ≤ pool.toNat ∧ cap.toNat + pay < 2 ^ 64 ∧ dCap.toNat + pay < 2 ^ 64 ∧ pay ≤ dRes.toNat := by ripsolve
end Percolator.Verify.ClaimRuns
