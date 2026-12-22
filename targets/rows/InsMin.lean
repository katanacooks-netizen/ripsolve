import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsMinShares
open Percolator.InsuranceModule
theorem mint_round {total nav amount : Nat} (hNav : 0 < nav) (hTotal : 0 < total) :
    let mint := insDepositMintNat total nav amount
    mint * nav ≤ amount * total ∧ amount * total < mint * nav + nav := by ripsolve
end Percolator.Verify.InsMinShares
