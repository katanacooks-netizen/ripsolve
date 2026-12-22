import Flat
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core.Impl Ripsolve

/-- Op 17, claim from a resolved market: the winner is paid `posPnl * num / den`, rounded down, out of the pool; it succeeds exactly when
the pool and the books cover that. -/
theorem claimCompute_iff (lb posPnl num den pool totPnl dRes dCap cap slot : UInt64) (pool' dRes' cap' dCap' totPnl' : UInt64) :
    (claimCompute ((lb, posPnl, num, den), (pool, totPnl, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', totPnl') ↔
    let pay := if den = 0 then 0 else posPnl.toNat * num.toNat / den.toNat
    (pay ≤ pool.toNat ∧ pay ≤ dRes.toNat ∧ cap.toNat + pay < 2 ^ 64 ∧ dCap.toNat + pay < 2 ^ 64 ∧ posPnl ≤ totPnl) ∧
    pool'.toNat = pool.toNat - pay ∧ dRes'.toNat = dRes.toNat - pay ∧ cap'.toNat = cap.toNat + pay ∧ dCap'.toNat = dCap.toNat + pay ∧
    totPnl'.toNat = totPnl.toNat - posPnl.toNat := by ripsolve
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.claimCompute_iff
