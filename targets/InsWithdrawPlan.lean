import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsWithdrawPlan
open InsuranceModule
/-- An insurance withdrawal that succeeds pays at least the minimum that the user asked for. The result is a record with one name. -/
theorem pays_min {a : WithdrawRead} {slot : UInt64} {p : WithdrawPlan} (h : (withdrawCompute a slot).eval = .ok p) : a.minPayout.toNat ≤ p.payout.toNat := by ripsolve
end Percolator.Verify.InsWithdrawPlan
