import Percolator.Verify.Ripsolve
import OpOutcome
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
def OracleRulesHold' (slot : UInt64) (ix : ByteArray) (pre : Market) : Prop :=
  pre.lastOracleSlot < slot ∧ 0 < (ixPrice ix).toNat ∧ ixPrice ix ≤ MAX_PRICE ∧
  (noPositions pre → ixSign ix = 0 ∧ ixFunding ix = 0) ∧ (pre.fundingCfg = 0 → ixSign ix = 0 ∧ ixFunding ix = 0) ∧
  (¬ noPositions pre → (priceDiff ix pre).toNat + (ixFunding ix).toNat < moveCap slot pre ∧
    (pre.fundingCfg ≠ 0 → ixSign ix ≤ 1)) ∧
  (¬ noPositions pre ∧ pre.fundingCfg ≠ 0 →
    (ixFunding ix).toNat ≤ oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot))

theorem oracleCompute_iff (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice, pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort), (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold' slot ix pre ∧ OracleFits slot ix pre ∧ KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧
      prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
        pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma := by ripsolve
end Percolator.Core.Audit
