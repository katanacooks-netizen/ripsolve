import Percolator.Core.Proofs.OpOutcomeOracleGenerated

/-!
# The oracle rules of the Audit file say the same as the rules in the shape of the code
-/
namespace Percolator.Core.Proofs
open Percolator.Core.Audit LeanSVM LeanSVM.Verify Percolator Percolator.Core.Impl

theorem priceDiff_eq (ix : ByteArray) (pre : Market) :
    (Flat.priceDiff ix pre).toNat = (priceMove ix pre).natAbs := by
  unfold Flat.priceDiff priceMove
  split <;> rename_i h <;> rw [ge_iff_le, UInt64.le_iff_toNat_le] at h
  · rw [MathAuto.toNat_sub_eq h]; omega
  · rw [MathAuto.toNat_sub_eq (by omega)]; omega

theorem net_nat (p m d f : UInt64) (g : UInt8) (hd : d.toNat = ((p.toNat : Int) - m.toNat).natAbs)
    (small : d.toNat + f.toNat < 2 ^ 64) :
    let long : Int := if g = 0 then (p.toNat : Int) - m.toNat - f.toNat
      else (p.toNat : Int) - m.toNat + f.toNat
    (Flat.oracleNet p m d g f).2.toNat = long.natAbs ∧
      ((Flat.oracleNet p m d g f).2 ≠ 0 → ((Flat.oracleNet p m d g f).1 = true ↔ 0 ≤ long)) := by
  intro long
  have add : (d + f).toNat = d.toNat + f.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt small]
  have f0 : (f == 0) = true ↔ f.toNat = 0 := by rw [beq_iff_eq, ← UInt64.toNat_inj]; rfl
  have g0 : (g == 0) = true ↔ g = 0 := beq_iff_eq
  have ne (x : UInt64) : x ≠ 0 ↔ x.toNat ≠ 0 := by rw [ne_eq, ← UInt64.toNat_inj]; rfl
  have sub1 (h : f ≤ d) : (d - f).toNat = d.toNat - f.toNat :=
    MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp h)
  have sub2 (h : ¬ f ≤ d) : (f - d).toNat = f.toNat - d.toNat :=
    MathAuto.toNat_sub_eq (by rw [UInt64.le_iff_toNat_le] at h; omega)
  have le : f ≤ d ↔ f.toNat ≤ d.toNat := UInt64.le_iff_toNat_le
  simp only [ne]
  unfold Flat.oracleNet
  by_cases z : g = 0 <;> simp only [z, long, bne, ite_true, ite_false, beq_self_eq_true,
      Bool.not_true, Bool.false_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      not_false_iff, gt_iff_lt, ge_iff_le, UInt64.lt_iff_toNat_lt] <;>
  · repeat' split
    all_goals try rename_i h; have := sub1 h
    all_goals try rename_i h; have := sub2 h
    all_goals simp_all <;> omega

theorem small_of {slot : UInt64} {ix : ByteArray} {pre : Market} (r : OracleRulesHold slot ix pre)
    (cap : ¬ noPositions pre → moveCap slot pre < 2 ^ 64) :
    (Flat.priceDiff ix pre).toNat + (ixFunding ix).toNat < 2 ^ 64 := by
  by_cases e : noPositions pre
  · have := (Flat.priceDiff ix pre).toNat_lt
    rw [(r.empty e).2]; exact this
  · have := r.cap e; have := cap e; rw [priceDiff_eq]; omega

theorem net_eq {ix : ByteArray} {pre : Market}
    (small : (Flat.priceDiff ix pre).toNat + (ixFunding ix).toNat < 2 ^ 64) :
    (Flat.netMove ix pre).2.toNat = (longMove ix pre).natAbs ∧
      ((Flat.netMove ix pre).2 ≠ 0 → ((Flat.netMove ix pre).1 = true ↔ 0 ≤ longMove ix pre)) :=
  net_nat _ _ _ _ _ (priceDiff_eq ix pre) small

theorem zero_iff (r : UInt64) : r.toNat = 0 ↔ r = 0 := by rw [← UInt64.toNat_inj]; rfl
theorem gain_eq (oi raw : UInt64) (dK : Nat) :
    Flat.gainK oi.toNat raw.toNat dK = gainK oi raw dK := by
  simp only [Flat.gainK, gainK, zero_iff, UInt64.le_iff_toNat_le]
theorem loss_eq (oi raw : UInt64) (dK : Nat) :
    Flat.lossK oi.toNat raw.toNat dK = lossK oi raw dK := by
  simp only [Flat.lossK, lossK, zero_iff]
theorem gain_zero (oi raw : UInt64) : gainK oi raw 0 = 0 := by simp [gainK]
theorem loss_zero (oi raw : UInt64) : lossK oi raw 0 = 0 := by
  unfold lossK
  split
  · rfl
  · rename_i h
    have : raw.toNat ≠ 0 := mt (zero_iff raw).mp h
    exact Nat.div_eq_of_lt (by omega)

theorem KUpdate_iff {ix : ByteArray} {pre : Market} {kL kS : UInt64}
    (small : (Flat.priceDiff ix pre).toNat + (ixFunding ix).toNat < 2 ^ 64) :
    KUpdate ix pre kL kS ↔
      Flat.KUpdate pre (Flat.netMove ix pre).1 (Flat.netMove ix pre).2 kL kS := by
  obtain ⟨size, side⟩ := net_eq small
  unfold KUpdate Flat.KUpdate
  simp only [gain_eq, loss_eq, size]
  by_cases z : (Flat.netMove ix pre).2 = 0
  · have n : (longMove ix pre).natAbs = 0 := size.symm.trans ((zero_iff _).mpr z)
    simp only [n, z, Nat.zero_mul, gain_zero, loss_zero, Nat.add_zero, UInt64.toNat_inj, ne_eq,
      not_true, false_implies, and_true, true_implies]
    split
    · rfl
    · exact and_comm
  · simp only [z, ne_eq, not_false_iff, true_implies, false_implies, true_and]
    have side := side z
    by_cases p : 0 ≤ longMove ix pre
    · simp only [p, ite_true, side.mpr p, true_implies, Bool.true_eq_false, false_implies, and_true]
      omega
    · have q : (Flat.netMove ix pre).1 = false := Bool.eq_false_iff.mpr (mt side.mp p)
      simp only [p, ite_false, q, true_implies, Bool.false_eq_true, false_implies, true_and]
      omega

theorem cap_eq (slot : UInt64) (pre : Market) : Flat.moveCap slot pre = moveCap slot pre := by
  have half (b : UInt64) : b >>> 1 = b / 2 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_div, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  simp only [Flat.moveCap, moveCap, beq_iff_eq, gt_iff_lt, half]

theorem rules_iff (slot : UInt64) (ix : ByteArray) (pre : Market) :
    OracleRulesHold slot ix pre ↔ Flat.OracleRulesHold slot ix pre := by
  unfold Flat.OracleRulesHold
  rw [cap_eq, priceDiff_eq]
  have pos : 0 < ixPrice ix ↔ 0 < (ixPrice ix).toNat := UInt64.lt_iff_toNat_lt
  constructor
  · intro r
    exact ⟨r.later, pos.mp r.price.1, r.price.2, r.empty, r.off,
      fun e => ⟨r.cap e, fun _ => r.sign⟩, fun _ => r.fundingCap⟩
  · rintro ⟨l, p, m, e, o, c, f⟩
    have none (h : ixSign ix = 0 ∧ ixFunding ix = 0) (n : Nat) :
        ixSign ix ≤ 1 ∧ (ixFunding ix).toNat ≤ n := by
      rw [h.1, h.2]; exact ⟨by decide, Nat.zero_le _⟩
    have both : ixSign ix ≤ 1 ∧ (ixFunding ix).toNat ≤
        oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot) := by
      by_cases z : noPositions pre
      · exact none (e z) _
      by_cases q : pre.fundingCfg = 0
      · exact none (o q) _
      exact ⟨(c z).2 q, f ⟨z, q⟩⟩
    exact ⟨l, ⟨pos.mpr p, m⟩, both.1, e, o, both.2, fun h => (c h).1⟩

theorem fits_iff {slot : UInt64} {ix : ByteArray} {pre : Market} (r : OracleRulesHold slot ix pre) :
    OracleFits slot ix pre ↔ Flat.OracleFits slot ix pre := by
  have off (h : pre.fundingCfg = 0) :
      oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot) = 0 := by
    simp [oracleFundingCap, h]
  have kl := pre.kLong.toNat_lt
  have ks := pre.kShort.toNat_lt
  have nat {a : Nat} (h : a < 2 ^ 64) : (UInt64.ofNat a).toNat = a := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
  have key (cap : ¬ noPositions pre → moveCap slot pre < 2 ^ 64) :
      ((longMove ix pre).natAbs * K_SCALE.toNat < 2 ^ 64 ∧
        ∃ kLong kShort : UInt64, KUpdate ix pre kLong kShort) ↔
      ((Flat.netMove ix pre).2 ≠ 0 → (Flat.netMove ix pre).2.toNat * K_SCALE.toNat < 2 ^ 64 ∧
        if (Flat.netMove ix pre).1 then
          pre.kLong.toNat + Flat.gainK pre.oiLong.toNat pre.rawBasisLong.toNat
            ((Flat.netMove ix pre).2.toNat * K_SCALE.toNat) < 2 ^ 64 ∧
          Flat.lossK pre.oiShort.toNat pre.rawBasisShort.toNat
            ((Flat.netMove ix pre).2.toNat * K_SCALE.toNat) ≤ pre.kShort.toNat
        else
          pre.kShort.toNat + Flat.gainK pre.oiShort.toNat pre.rawBasisShort.toNat
            ((Flat.netMove ix pre).2.toNat * K_SCALE.toNat) < 2 ^ 64 ∧
          Flat.lossK pre.oiLong.toNat pre.rawBasisLong.toNat
            ((Flat.netMove ix pre).2.toNat * K_SCALE.toNat) ≤ pre.kLong.toNat) := by
    have small := small_of r cap
    have size := (net_eq small).1
    simp only [KUpdate_iff small, ← size]
    generalize Flat.netMove ix pre = net
    obtain ⟨b, d⟩ := net
    by_cases z : d = 0
    · subst z
      simp only [Flat.KUpdate, ne_eq, not_true, false_implies, and_true, true_implies, iff_true]
      exact ⟨by decide, _, _, rfl, rfl⟩
    · simp only [Flat.KUpdate, z, ne_eq, not_false_iff, true_implies, false_implies, true_and]
      refine and_congr_right fun _ => ?_
      cases b <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
        false_implies, true_implies, true_and, and_true]
      · constructor
        · rintro ⟨a, s, h1, _, h3⟩; have := s.toNat_lt; exact ⟨by omega, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨.ofNat _, .ofNat _, nat h1, nat (by omega), h2⟩
      · constructor
        · rintro ⟨a, s, h1, _, h3⟩; have := a.toNat_lt; exact ⟨by omega, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨.ofNat _, .ofNat _, nat h1, nat (by omega), h2⟩
  unfold Flat.OracleFits
  rw [cap_eq, priceDiff_eq]
  constructor
  · intro f
    exact ⟨f.openInterest, fun e => ⟨f.cap e, fun _ => f.fundingCap e⟩,
      (key f.cap).mp ⟨f.move, f.indexes⟩⟩
  · rintro ⟨o, c, m⟩
    obtain ⟨m, i⟩ := (key fun e => (c e).1).mpr m
    refine ⟨o, fun e => (c e).1, fun e h => ?_, m, i⟩
    by_cases q : pre.fundingCfg = 0
    · rw [off q]; decide
    · exact (c e).2 q h

theorem empty_eq (pre : Market) : decide (noPositions pre) =
    (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0) := by
  rw [Bool.eq_iff_iff]
  simp only [noPositions, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem effect_iff {slot : UInt64} {ix : ByteArray} {pre post : Market}
    (r : OracleRulesHold slot ix pre) (f : OracleFits slot ix pre) :
    OracleEffect slot ix pre post ↔ Flat.OracleEffect slot ix pre post := by
  unfold Flat.OracleEffect
  rw [← KUpdate_iff (small_of r f.cap), ← empty_eq]
  exact ⟨fun e => ⟨e.indexes, e.fields⟩, fun e => ⟨e.1, e.2⟩⟩

/-- **Op 4's computation succeeds exactly when the rules hold and the numbers fit.** Then it returns
the new indexes and the premium. -/
theorem oracleCompute_rules (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice,
        pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort),
          (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧ KUpdate ix pre kL kS ∧
      prem = oraclePremiumPure (decide (noPositions pre)) pre.fundingCfg
        (slot - pre.lastOracleSlot) pre.premiumEwma := by
  rw [Flat.oracleCompute_iff, ← rules_iff, ← empty_eq]
  refine and_congr_right fun r => ?_
  rw [← fits_iff r]
  exact and_congr_right fun f => and_congr_left fun _ => (KUpdate_iff (small_of r f.cap)).symm

/-- **The oracle rules imply the formula that the two removed theorems proved.** -/
theorem OracleRules_flat {slot : UInt64} {ix : ByteArray} {pre post : Market}
    (h : OracleRules slot ix pre post) : Flat.OracleRules slot ix pre post := by
  obtain ⟨r, f, e⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := (rules_iff slot ix pre).mp r
  obtain ⟨k, e⟩ := (effect_iff r f).mp e
  exact ⟨r1, r2, r3, congrArg Market.markPrice e, congrArg Market.lastOracleSlot e,
    r4, r5, r6, r7, k, by rw [e]⟩

end Percolator.Core.Proofs
