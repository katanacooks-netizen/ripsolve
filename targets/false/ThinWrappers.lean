import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.Withdraw
namespace Percolator.Verify.ThinWrappers
open Percolator.Core.Impl
/-- False: the vault balance is not known to cover the amount. -/
theorem succeeds {r : WithdrawRead} (h : r.amount.toNat ≤ r.freeCap.toNat) (h2 : r.freeCap.toNat - r.amount.toNat + r.lockedMm.toNat < 2 ^ 64)
    (h3 : r.totalIm.toNat ≤ r.freeCap.toNat - r.amount.toNat + r.lockedMm.toNat) (h4 : r.amount.toNat ≤ r.totCap.toNat) :
    (withdrawCompute r).eval = .ok (r.freeCap - r.amount, r.totCap - r.amount, r.vaultBal - r.amount) := by ripsolve
end Percolator.Verify.ThinWrappers
