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
  have hK : K_SCALE.toNat = 10000 := rfl
  have s1 : x46 = x21 := by keep e39 e40 e41 e42 e43 e44 e45 e46 e20 e21; grind
  subst s1
  have u25 : x25 < 2^64 → x29.toNat = x25 := by keep e29; intro h; subst e29; exact UInt64.toNat_ofNat_of_lt' h
  have u28 : x28 < 2^64 → x32.toNat = x28 := by keep e32; intro h; subst e32; exact UInt64.toNat_ofNat_of_lt' h
  have u24 : x19.toNat * 10000 < 2^64 → x24.toNat = x19.toNat * 10000 := by
    keep e24 hK; intro h; rw [← e24]; split
    · rw [UInt64.toNat_mul, hK]; exact Nat.mod_eq_of_lt h
    · grind
  have main : (0 < x19 → x19.toNat * K_SCALE.toNat < 2 ^ 64) ∧ (x19 ≠ 0 → (x22 ≠ 0 ∧ ¬x22 ≤ x23 → x25 < 2 ^ 64)) ∧ (x19 ≠ 0 → (x26 ≠ 0 → x28 < 2 ^ 64)) ∧
     ((x46 = true → k1.toNat + x31.toNat < 2 ^ 64) ∧ (x46 = false → x34 ≤ k1)) ∧ (x46 = true → x34 ≤ k2) ∧ (x46 = false → k2.toNat + x31.toNat < 2 ^ 64) ↔
     (x19 ≠ 0 → x19.toNat * K_SCALE.toNat < 2 ^ 64 ∧
                if x46 = true then k1.toNat + x48 < 2 ^ 64 ∧ x50 ≤ k2.toNat
                else k2.toNat + x52 < 2 ^ 64 ∧ x54 ≤ k1.toNat) := by
    simp only [hK] at *
    keep e22 e23 e26 e27 e30 e31 e33 e34 e25 e28 e47 e48 e49 e50 e51 e52 e53 e54 u25 u28 u24
    by_cases fit : x19.toNat * 10000 < 2 ^ 64
    · have q := u24 fit
      rw [q] at e25 e28
      cases x46 <;> simp only [Bool.false_eq_true, ite_true, ite_false] at * <;> subst e22 e23 e26 e27
      · have a1 : x25 = x51 := e25.symm.trans e51
        have a2 : x28 = x53 := e28.symm.trans e53
        subst a1 a2; clear e25 e28 e51 e53 e47 e49; grind
      · have a1 : x25 = x47 := e25.symm.trans e47
        have a2 : x28 = x49 := e28.symm.trans e49
        subst a1 a2; clear e25 e28 e51 e53 e47 e49; grind
    · grind
  sorry
end Percolator.Core.Audit
