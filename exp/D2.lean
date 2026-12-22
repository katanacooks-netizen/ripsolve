import Flat
import OpOutcome
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
set_option pp.deepTerms true
theorem T (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice, pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort), (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧ KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧
      prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
        pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma := by
  unfold OracleRulesHold OracleFits KUpdate noPositions moveCap oracleFundingCap gainK lossK netMove priceDiff oracleNet
  generalize ixPrice ix = newP
  generalize ixSign ix = fSign
  generalize ixFunding ix = fE6
  generalize pre.lastOracleSlot = lastS
  generalize pre.markPrice = oldP
  generalize pre.maxMoveBps = rawMax
  generalize pre.fundingCfg = fCfg
  generalize pre.oiLong = oiL
  generalize pre.oiShort = oiS
  generalize pre.rawBasisLong = rL
  generalize pre.rawBasisShort = rS
  generalize pre.kLong = k1
  generalize pre.kShort = k2
  generalize pre.premiumEwma = pr
  generalize hpp : oraclePremiumPure _ _ _ _ = pp
  apply Iff.trans (Has.eval (by delta oracleCompute; dsimp only; has_rule) _)
  rw [hpp]
  simp only [Prod.mk.injEq]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, gt_iff_lt, ge_iff_le, implies_true, and_true]
  flat
  clear hpp
  have s2 : x11 = x38 := by
    have : x10.toNat = max oiL.toNat oiS.toNat := by keep e10; grind
    rw [← e11, ← e38, this]
  sorry
end Percolator.Core.Audit
