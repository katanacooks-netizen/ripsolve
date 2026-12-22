import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.ShareHint
open Percolator.InsuranceModule
theorem mono {b x y s t : Nat} (ht : 0 < t) (hs : 0 < s) (h : insWithdrawPayoutNat b x s * (s * t) ≤ b * (y * t)) : insWithdrawPayoutNat b x s ≤ insWithdrawPayoutNat b (y * t) (s * t) := by ripsolve
end Percolator.Verify.ShareHint
