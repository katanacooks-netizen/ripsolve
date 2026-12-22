import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsMinShares
open Percolator.InsuranceModule
theorem round_up {total nav amount : Nat} (hNav : 0 < nav) :
    let mint := insDepositMintNat total nav amount
    amount * total < mint * nav + nav := by ripsolve
theorem back_1k {cash fronted total amount mint : Nat} (hCap : fronted = 0) (min : 1000 ≤ mint)
    (round : amount * total < mint * (cash + fronted) + (cash + fronted)) : 1000 * amount / 1001 * total ≤ mint * cash := by ripsolve
theorem back_10k {cash fronted total amount mint : Nat} (hCap : fronted = 0) (min : 10000 ≤ mint)
    (round : amount * total < mint * (cash + fronted) + (cash + fronted)) : 10000 * amount / 10001 * total ≤ mint * cash := by ripsolve
theorem back_1k_half {cash fronted total amount mint : Nat} (hCap : fronted ≤ cash) (min : 1000 ≤ mint)
    (round : amount * total < mint * (cash + fronted) + (cash + fronted)) : 1000 * amount / 2002 * total ≤ mint * cash := by ripsolve
theorem back_10k_half {cash fronted total amount mint : Nat} (hCap : fronted ≤ cash) (min : 10000 ≤ mint)
    (round : amount * total < mint * (cash + fronted) + (cash + fronted)) : 10000 * amount / 20002 * total ≤ mint * cash := by ripsolve
theorem redeem_fits {x mint cash amount total : Nat} (small : x ≤ amount) (h : x * total ≤ mint * cash) :
    x * (total + mint) ≤ mint * (cash + amount) := by ripsolve
theorem redeem {x mint cash amount total : Nat} (hTotal : 0 < total) (h : x * (total + mint) ≤ mint * (cash + amount)) :
    x ≤ insWithdrawPayoutNat mint (cash + amount) (total + mint) := by ripsolve
theorem small {amount : Nat} : 1000 * amount / 1001 ≤ amount ∧ 10000 * amount / 10001 ≤ amount ∧ 1000 * amount / 2002 ≤ amount ∧ 10000 * amount / 20002 ≤ amount := by ripsolve
theorem half {cash fronted cap : Nat} (hCap : fronted * 10_000 ≤ (cash + fronted) * cap) :
    (cap = 0 → fronted = 0) ∧ (cap = 5_000 → fronted ≤ cash) := by ripsolve

/-- An insurance deposit that mints at least 1,000 (or 10,000) shares can be withdrawn at once for all but 1/1,001 (or 1/10,001) of the
amount when nothing may be fronted, and for about half of it when up to half of the pool may be fronted. -/
theorem ins_deposit_min_shares_bound {cash fronted total amount maxFrontBps : Nat}
    (hTotal : 0 < total) (hNav : 0 < cash + fronted) (hCap : fronted * 10_000 ≤ (cash + fronted) * maxFrontBps) :
    let mint := insDepositMintNat total (cash + fronted) amount
    let payout := insWithdrawPayoutNat mint (cash + amount) (total + mint)
    (maxFrontBps = 0 →
      (1_000 ≤ mint → 1_000 * amount / 1_001 ≤ payout) ∧ (10_000 ≤ mint → 10_000 * amount / 10_001 ≤ payout)) ∧
    (maxFrontBps = 5_000 →
      (1_000 ≤ mint → 1_000 * amount / 2_002 ≤ payout) ∧ (10_000 ≤ mint → 10_000 * amount / 20_002 ≤ payout)) :=
  have up := round_up (total := total) (amount := amount) hNav
  have r {x : Nat} (a : x ≤ amount) (b) := redeem (cash := cash) hTotal (redeem_fits a b)
  ⟨fun e => ⟨fun m => r small.1 (back_1k ((half hCap).1 e) m up), fun m => r small.2.1 (back_10k ((half hCap).1 e) m up)⟩,
   fun e => ⟨fun m => r small.2.2.1 (back_1k_half ((half hCap).2 e) m up), fun m => r small.2.2.2 (back_10k_half ((half hCap).2 e) m up)⟩⟩
end Percolator.Verify.InsMinShares
