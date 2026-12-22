import Percolator.Verify.Ripsolve
namespace Percolator.Verify.IncentivesGenesis
/-- Whoever holds the whole score of an epoch receives the whole mint of that epoch. -/
theorem incentives_genesis_sole_submitter_payout (score cap totalScore : UInt64) (hSole : score = totalScore) (hPos : 0 < totalScore.toNat)
    (_hCap : 0 < cap.toNat) : score.toNat * cap.toNat / totalScore.toNat = cap.toNat := by ripsolve
end Percolator.Verify.IncentivesGenesis
