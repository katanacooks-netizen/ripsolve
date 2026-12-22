import Flat
import Percolator.Core.Impl.Withdraw
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core.Impl Ripsolve

/-- Op 7, withdraw collateral: succeeds exactly when the owner has it, margin still holds after it, and the books cover it. -/
theorem withdrawCompute_iff (r : WithdrawRead) (free' tot' bal' : UInt64) :
    (withdrawComputeSpec r).eval = .ok (free', tot', bal') ↔
    (r.amount ≤ r.freeCap ∧ r.totalIm.toNat + r.amount.toNat ≤ r.freeCap.toNat + r.lockedMm.toNat ∧
      r.freeCap.toNat - r.amount.toNat + r.lockedMm.toNat < 2 ^ 64 ∧ r.amount ≤ r.totCap ∧ r.amount ≤ r.vaultBal) ∧
    free'.toNat + r.amount.toNat = r.freeCap.toNat ∧ tot'.toNat + r.amount.toNat = r.totCap.toNat ∧ bal'.toNat + r.amount.toNat = r.vaultBal.toNat := by ripsolve
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.withdrawCompute_iff
