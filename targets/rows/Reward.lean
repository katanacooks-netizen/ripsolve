import Percolator.Verify.Ripsolve
import Percolator.RewardModule
namespace Percolator.Verify.RewardResolvedDrain
open Percolator.RewardModule
/-- A resolved market's final reward drain runs without virtual bids, so any positive bid clears the whole pot at once: everything is
paid out and nothing rolls over. -/
theorem reward_resolved_submin_zero_virt_clears (Q B : Nat) (hB : 0 < B) :
    epochQuotePaidNat Q B 0 = Q ∧ epochRolloverNat Q B 0 = 0 := by ripsolve
end Percolator.Verify.RewardResolvedDrain
