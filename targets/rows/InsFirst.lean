import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsFirstDeposit
open Percolator.InsuranceModule
/-- The first insurance deposit mints shares, leaves at least the dead shares locked (with any amount donated before it), and each minted
share is worth exactly one atom, so a donation made before the first deposit cannot be taken out. -/
theorem first_ins_deposit_locks_donation (donation amount : Nat) (h : DEAD_INS_SHARES.toNat < amount) :
    let S := donation + amount
    let mint := insDepositMintNat 0 donation amount
    0 < mint ∧ DEAD_INS_SHARES.toNat ≤ S - mint ∧ insWithdrawPayoutNat mint S S = mint := by ripsolve
end Percolator.Verify.InsFirstDeposit
