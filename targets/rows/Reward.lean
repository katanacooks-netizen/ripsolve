import Percolator.Verify.Ripsolve
import Percolator.RewardModule
namespace Percolator.Verify.RewardResolvedDrain
open Percolator.RewardModule
/-- When a resolved market's final reward pot is below the minimum batch, or is a single atom, it is sold without virtual bids. Any positive
bid then clears the whole pot at once: everything is paid out and nothing rolls over. A larger final pot does have virtual bids. -/
theorem reward_resolved_submin_zero_virt_clears (Q B : Nat) (hB : 0 < B) :
    epochQuotePaidNat Q B 0 = Q ∧ epochRolloverNat Q B 0 = 0 := by ripsolve
end Percolator.Verify.RewardResolvedDrain
