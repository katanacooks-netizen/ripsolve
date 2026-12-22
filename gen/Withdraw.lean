import Flat
import Percolator.Core.Impl.Withdraw
set_option maxHeartbeats 4000000
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query Percolator Percolator.Core.Impl Ripsolve

/-- Op 7, withdraw collateral: succeeds exactly when the owner has it, margin still holds after it, and the books cover it. -/
theorem withdrawCompute_iff (r : WithdrawRead) (free' tot' bal' : UInt64) :
    (withdrawComputeSpec r).eval = .ok (free', tot', bal') ↔
    (r.amount ≤ r.freeCap ∧ r.totalIm.toNat + r.amount.toNat ≤ r.freeCap.toNat + r.lockedMm.toNat ∧
      r.freeCap.toNat - r.amount.toNat + r.lockedMm.toNat < 2 ^ 64 ∧ r.amount ≤ r.totCap ∧ r.amount ≤ r.vaultBal) ∧
    free'.toNat + r.amount.toNat = r.freeCap.toNat ∧ tot'.toNat + r.amount.toNat = r.totCap.toNat ∧ bal'.toNat + r.amount.toNat = r.vaultBal.toNat := by
  flatten
  have b_bal' := bal'.toNat_lt
  have b_free' := free'.toNat_lt
  have b_tot' := tot'.toNat_lt
  have b_v1 := v1.toNat_lt
  have b_v2 := v2.toNat_lt
  have b_v5 := v5.toNat_lt
  have b_v6 := v6.toNat_lt
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · keep h0; closer
    · keep ds1 ds2 b_v1 h0 h3; closer
    · keep ds1 b_v2 h2; closer
    · keep h4; closer
    · keep h5; closer
    · keep ds1 b_v2 h0 h6; closer
    · keep ds3 b_v5 h4 h7; closer
    · keep ds4 b_v6 h5 h8; closer
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · keep h0; closer
    · keep h0; closer
    · keep ds1 b_v1 h2 h5; closer
    · keep ds1 ds2 b_v2 h1 h2; closer
    · keep h3; closer
    · keep h4; closer
    · keep ds1 b_free' b_v1 h5; closer
    · keep ds3 b_tot' b_v1 h6; closer
    · keep ds4 b_bal' b_v1 h7; closer
end Percolator.Core.Audit
#print axioms Percolator.Core.Audit.withdrawCompute_iff
