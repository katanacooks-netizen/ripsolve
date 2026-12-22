import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
import Percolator.OracleAdapter
/-! Weighted averages, shares of one amount, and a deposit withdrawn at once: each needs a product that the program never computes. -/
namespace Percolator.Verify.Shapes
open Percolator.InsuranceModule Percolator.OracleAdapter
theorem ewma_high {a b w : Nat} (hw : w ≤ 10000) (h : a ≤ b) : ewmaBlendNat a b w ≤ b := by ripsolve
theorem ewma_low_falling {a b w : Nat} (h : b ≤ a) : b ≤ ewmaBlendNat a b w := by ripsolve
theorem ewma_between {a b w : Nat} (ha : 0 < a) : min a b ≤ ewmaBlendNat a b w ∧ ewmaBlendNat a b w ≤ max a b := by ripsolve
theorem average {a b w d : Nat} (hd : 0 < d) (hw : w ≤ d) : min a b ≤ (w * a + (d - w) * b) / d ∧ (w * a + (d - w) * b) / d ≤ max a b := by ripsolve
theorem ewma_u64 {a b w : UInt64} (ha : a.toNat ≤ 1000000000000) (hb : b.toNat ≤ 1000000000000) :
    min a.toNat b.toNat ≤ (ewmaBlendU64 a b w).toNat ∧ (ewmaBlendU64 a b w).toNat ≤ max a.toNat b.toNat := by ripsolve
theorem split_two {s t cash total : Nat} (h : s + t ≤ total) :
    insWithdrawPayoutNat s cash total + insWithdrawPayoutNat t cash total ≤ cash := by ripsolve
theorem split_three {s t u cash total : Nat} (h : s + t + u ≤ total) :
    insWithdrawPayoutNat s cash total + insWithdrawPayoutNat t cash total + insWithdrawPayoutNat u cash total ≤ cash := by ripsolve
theorem split_bps {a f g : Nat} (h : f + g ≤ 10000) : a * f / 10000 + a * g / 10000 ≤ a := by ripsolve
theorem split_join {s t cash total : Nat} : insWithdrawPayoutNat s cash total + insWithdrawPayoutNat t cash total ≤ insWithdrawPayoutNat (s + t) cash total := by ripsolve
theorem round_trip_let {total cash fronted amount : Nat} (hT : 0 < total) (hN : 0 < cash + fronted) :
    let mint := insDepositMintNat total (cash + fronted) amount
    insWithdrawPayoutNat mint (cash + amount) (total + mint) ≤ amount := by ripsolve
theorem round_trip_all {total nav amount : Nat} :
    insWithdrawPayoutNat (insDepositMintNat total nav amount) (nav + amount) (total + insDepositMintNat total nav amount) ≤ nav + amount := by ripsolve
end Percolator.Verify.Shapes
