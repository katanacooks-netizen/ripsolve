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
  have cB : BPS_DEN.toNat = 10000 := rfl
  have cS : (SLOTS_PER_8H * 10 : UInt64).toNat = 720000 := rfl
  have cS' : SLOTS_PER_8H.toNat = 72000 := rfl
  have cP : (POS_SCALE * SLOTS_PER_8H : UInt64).toNat = 72000000000 := rfl
  have cP' : POS_SCALE.toNat = 1000000 := rfl
  have b : (fCfg >>> 32 &&& 65535).toNat ≤ 65535 := UInt64.toNat_and .. ▸ Nat.and_le_right
  have later : lastS < slot := sorry
  have d5 : x5.toNat = min (slot - lastS).toNat 720000 := by keep e5 cS; grind
  have m : (fCfg >>> 32 &&& 65535).toNat * 100 * x5.toNat ≤ 65535 * 100 * 720000 := Nat.mul_le_mul (Nat.mul_le_mul_right _ b) (by omega)
  have w : ((fCfg >>> 32 &&& 65535) * 100 * x5).toNat = (fCfg >>> 32 &&& 65535).toNat * 100 * x5.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_mul, show (100 : UInt64).toNat = 100 from rfl, Nat.mod_eq_of_lt (a := _ * 100) (by omega), Nat.mod_eq_of_lt (by omega)]
  have s37 : x6 = x37 := by rw [← e6, ← e37, w, d5, cP, cP', cS']
  subst s37
  have u4 : x2 < 2 ^ 64 → x4.toNat = x2 := by keep e4; intro h; subst e4; exact UInt64.toNat_ofNat_of_lt' h
  have u7 : x6 < 2 ^ 64 → x7.toNat = x6 := by keep e7; intro h; subst e7; exact UInt64.toNat_ofNat_of_lt' h
  have nz : x5 ≠ 0 := by keep later e5 cS; have := UInt64.lt_iff_toNat_lt.mp later; grind
  have cap : (x2 < 2 ^ 64 ∧ x3 ≤ x4 ∧ (fCfg = 0 → fSign = 0 ∧ fE6 = 0) ∧ (fCfg ≠ 0 → (x5 ≠ 0 ∧ x4 - x3 ≠ 0 → x6 < 2 ^ 64) ∧ fSign ≤ 1 ∧ fE6 ≤ x9)) ↔
     (fCfg = 0 → fSign = 0 ∧ fE6 = 0) ∧ (x3.toNat + fE6.toNat ≤ x2 ∧ (fCfg ≠ 0 → fSign ≤ 1)) ∧ (fCfg ≠ 0 → fE6.toNat ≤ x6) ∧ x2 < 2 ^ 64 ∧ (fCfg ≠ 0 → x3.toNat < x2 → x6 < 2 ^ 64) := by
    keep u4 u7 nz e8 e9
    grind
  sorry
end Percolator.Core.Audit
