import Percolator.Verify.Ripsolve
import OpOutcome
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
def lossK' (oiL rL dK : Nat) : Nat := if rL = 0 then dK else oiL * dK / rL
def KUpdate' (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  let dK := netDelta.toNat * K_SCALE.toNat
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧
  (netDelta ≠ 0 → netLong = true →
    kL.toNat = pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    kS.toNat = pre.kShort.toNat - lossK' pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    lossK' pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false →
    kS.toNat = pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    kL.toNat = pre.kLong.toNat - lossK' pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    lossK' pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat)

theorem oracleCompute_iff (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice, pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort), (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧ KUpdate' pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧
      prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
        pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma := by ripsolve
end Percolator.Core.Audit
