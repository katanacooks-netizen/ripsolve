import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsMinShares
open Percolator.InsuranceModule
/-- An insurance deposit that mints at least 1,000 (or 10,000) shares can be withdrawn at once for all but 1/1,001 (or 1/10,001) of the
amount when nothing may be fronted, and for about half of it when up to half of the pool may be fronted. -/
theorem ins_deposit_min_shares_bound {cash fronted total amount maxFrontBps : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted) (hCap : fronted * 10_000 ≤ (cash + fronted) * maxFrontBps) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    (maxFrontBps = 0 →
      (1_000 ≤ mint → 1_000 * amount / 1_001 ≤ payout) ∧ (10_000 ≤ mint → 10_000 * amount / 10_001 ≤ payout)) ∧
    (maxFrontBps = 5_000 →
      (1_000 ≤ mint → 1_000 * amount / 2_002 ≤ payout) ∧ (10_000 ≤ mint → 10_000 * amount / 20_002 ≤ payout)) := by ripsolve
end Percolator.Verify.InsMinShares
