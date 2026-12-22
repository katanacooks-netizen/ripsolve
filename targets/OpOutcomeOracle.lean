import Percolator.Verify.Ripsolve
import Percolator.Core.Proofs.OpOutcomeOracleCompute

/-!
# Op 4: `oracleCompute` succeeds exactly when the rules hold
-/
namespace Percolator.Core.Proofs.Flat
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve

theorem oracleCompute_iff (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice,
        pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort),
          (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧
        KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧
      prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 &&
          pre.rawBasisShort == 0)
        pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma := by ripsolve
end Percolator.Core.Proofs.Flat
