import Percolator.Audit.OpOutcome
import Percolator.Core.Proofs.OpOutcomeCompute

/-!
# Op 4: what `oracleCompute` does, in exact numbers

It is about the computation alone, however the program was entered.
-/
namespace Percolator.Core.Proofs
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Percolator.Core.Proofs.OpOutcomeLib

/-! ### The computation, cut into three pieces (`cut`, by `rfl`) -/
def capCheck (sign : UInt8) (fund last old rawMax cfg diff : UInt64) (empty : Bool) (slot : UInt64)
    : Scalar Unit :=
  condScalar empty (Scalar.require (sign == 0 && fund == 0) PErr.oracleClamp) do
    let maxA ← Scalar.mulDiv old (if slot == last + 1 && rawMax > 1 then rawMax >>> 1 else rawMax)
        BPS_DEN
    Scalar.require (diff <= maxA) PErr.oracleClamp
    condScalar (cfg == 0) (Scalar.require (sign == 0 && fund == 0) PErr.oracleClamp) do
      let dtC := if slot - last < SLOTS_PER_8H * 10 then slot - last else SLOTS_PER_8H * 10
      let maxFD ← condScalar (dtC == 0 || maxA - diff == 0) (Scalar.pure 0)
        (Scalar.mulDiv old (((cfg >>> 32) &&& 0xFFFF) * 100 * dtC) (POS_SCALE * SLOTS_PER_8H))
      Scalar.require (sign <= 1 && fund <= (if maxFD < maxA - diff then maxFD else maxA - diff))
          PErr.oracleClamp
def oiCheck (price maxOi : UInt64) : Scalar Unit :=
  condScalar (maxOi > 0) (do
    Scalar.require ((← mulDivCeil maxOi price POS_SCALE) <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded)
        (Scalar.pure ())
/-- `W` is the winning side, `L` the losing side. -/
def move (netDelta oiW rW oiL rL : UInt64) : Scalar (UInt64 × UInt64) := do
  let dK ← condScalar (netDelta > 0) (checkedMul netDelta K_SCALE Err.arithmeticOverflow)
      (Scalar.pure 0)
  let g ← condScalar (netDelta == 0) (Scalar.pure 0) (condScalar (rW == 0 || oiW >= rW)
      (Scalar.pure dK) (Scalar.mulDiv oiW dK rW))
  let l ← condScalar (netDelta == 0) (Scalar.pure 0) (condScalar (rL == 0) (Scalar.pure dK)
      (mulDivCeil oiL dK rL))
  return (g, l)

theorem move_ok (d oiW rW oiL rL : UInt64) {Q : UInt64 × UInt64 → Prop} : Ok (move d oiW rW oiL rL)
    Q ↔
    if d = 0 then Q (0, 0) else
      d.toNat * K_SCALE.toNat < 2 ^ 64 ∧ gainK oiW.toNat rW.toNat (d.toNat * K_SCALE.toNat) < 2 ^
          64 ∧
      lossK oiL.toNat rL.toNat (d.toNat * K_SCALE.toNat) < 2 ^ 64 ∧
      Q (.ofNat (gainK oiW.toNat rW.toNat (d.toNat * K_SCALE.toNat)),
          .ofNat (lossK oiL.toNat rL.toNat (d.toNat * K_SCALE.toNat))) := by
  by_cases h : d = 0
  · subst h; compute_iff [move]; simp
  have hp : (d > 0) = True := eq_true (UInt64.pos_iff_ne_zero.mpr h)
  have n0 (r : UInt64) : (r.toNat = 0) ↔ r = 0 := by rw [← UInt64.toNat_inj]; rfl
  by_cases hf : d.toNat * K_SCALE.toNat < 2 ^ 64
  case neg => compute_iff [move]; simp only [hf, h, hp, false_and, ite_false, true_implies]
  have t : d.toNat * K_SCALE.toNat = (d * K_SCALE).toNat := (MathAuto.toNat_mul_eq hf).symm
  compute_iff [move]
  simp only [t, h, hp, ite_false]
  have big := (d * K_SCALE).toNat_lt
  generalize d * K_SCALE = dK at *
  have gw : gainK oiW.toNat rW.toNat dK.toNat = if rW = 0 ∨ rW ≤ oiW then dK.toNat else oiW.toNat *
      dK.toNat / rW.toNat := by
    simp only [gainK, n0, UInt64.le_iff_toNat_le]
  have gl : lossK oiL.toNat rL.toNat dK.toNat = if rL =
      0 then dK.toNat else (oiL.toNat * dK.toNat + rL.toNat - 1) / rL.toNat := by
    simp only [lossK, n0]
  rw [gw, gl]
  by_cases hw : rW = 0 ∨ rW ≤ oiW <;> by_cases hl : rL = 0 <;> simp [hw, hl, big] <;> grind

theorem capCheck_ok (sign : UInt8) (fund last old rawMax cfg diff : UInt64) (empty : Bool)
    (slot : UInt64)
    (later : last < slot) :
    let cap := old.toNat * (if slot == last + 1 && rawMax > 1 then rawMax >>> 1 else rawMax).toNat /
        BPS_DEN.toNat
    let fcap := oracleFundingCap old cfg (slot - last)
    Ok (capCheck sign fund last old rawMax cfg diff empty slot) (fun _ => True) ↔
      (empty = true → sign = 0 ∧ fund = 0) ∧
      (empty = false → cap < 2 ^ 64 ∧ diff.toNat + fund.toNat ≤ cap ∧ (cfg = 0 → sign = 0 ∧ fund =
          0) ∧
        (cfg ≠ 0 → sign ≤ 1 ∧ fund.toNat ≤ fcap ∧ (diff.toNat < cap → fcap < 2 ^ 64))) := by
  intro cap fcap
  have dt : (slot - last) ≠ 0 := by
    intro h
    have := MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt later))
    rw [h] at this; have := UInt64.lt_iff_toNat_lt.mp later; simp at *; omega
  -- the funding rate as an exact number
  have hc : (SLOTS_PER_8H * 10 : UInt64).toNat = 720000 := rfl
  have hd : (POS_SCALE * SLOTS_PER_8H : UInt64).toNat = POS_SCALE.toNat * SLOTS_PER_8H.toNat := rfl
  have hn : (if slot - last < SLOTS_PER_8H * 10 then slot - last else SLOTS_PER_8H * 10).toNat =
      min (slot - last).toNat (SLOTS_PER_8H.toNat * 10) := by
    rw [show SLOTS_PER_8H.toNat * 10 = 720000 from rfl]
    split <;> simp only [UInt64.lt_iff_toNat_lt, hc] at * <;> omega
  have rate : (((cfg >>> 32) &&& 0xFFFF) * 100 *
      (if slot - last < SLOTS_PER_8H * 10 then slot - last else SLOTS_PER_8H * 10)).toNat =
      ((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min (slot - last).toNat (SLOTS_PER_8H.toNat * 10) :=
          by
    have m : ((cfg >>> 32) &&& 0xFFFF).toNat ≤ 65535 := UInt64.toNat_and .. ▸ Nat.and_le_right
    have l : min (slot - last).toNat (SLOTS_PER_8H.toNat * 10) ≤ 720000 := Nat.min_le_right ..
    have := Nat.mul_le_mul (Nat.mul_le_mul_right 100 m) l
    rw [UInt64.toNat_mul, UInt64.toNat_mul, hn, show (100 : UInt64).toNat = 100 from rfl,
        Nat.mod_eq_of_lt (a := _ * 100) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have nz : (if slot - last < SLOTS_PER_8H * 10 then slot - last else SLOTS_PER_8H * 10) ≠ 0 := by
    split
    · exact dt
    · decide
  have f : old.toNat * (((cfg >>> 32) &&& 0xFFFF).toNat * 100 * min (slot - last).toNat
      (SLOTS_PER_8H.toNat * 10)) /
      (POS_SCALE.toNat * SLOTS_PER_8H.toNat) = fcap := rfl
  cases empty
  case true => compute_iff [capCheck]; simp
  by_cases fits : cap < 2 ^ 64
  case neg =>
      compute_iff [capCheck]; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      cap] at fits ⊢; simp [fits]
  have ec : (UInt64.ofNat cap).toNat = cap := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits]
  have ec' : cap = old.toNat * (if slot == last + 1 && rawMax > 1 then rawMax >>> 1 else
      rawMax).toNat / BPS_DEN.toNat := rfl
  compute_iff [capCheck]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ec'
  simp only [rate, hd, f, ← ec', fits, nz]
  generalize cap = C at *
  by_cases dl : diff ≤ UInt64.ofNat C
  case neg => rw [UInt64.le_iff_toNat_le, ec] at dl; simp [UInt64.le_iff_toNat_le, ec, dl]; omega
  have rem := MathAuto.toNat_sub_eq (UInt64.le_iff_toNat_le.mp dl)
  rw [ec] at rem
  have r0 : UInt64.ofNat C - diff = 0 ↔ C = diff.toNat := by
    rw [← UInt64.toNat_inj, rem]; rw [UInt64.le_iff_toNat_le, ec] at dl; simp; omega
  have dl' := UInt64.le_iff_toNat_le.mp dl
  rw [ec] at dl'
  generalize UInt64.ofNat C - diff = R at *
  have pd : POS_SCALE * SLOTS_PER_8H ≠ 0 := by decide
  have bd : BPS_DEN ≠ 0 := by decide
  generalize (if slot - last < SLOTS_PER_8H * 10 then slot - last else SLOTS_PER_8H * 10) =
      dtC at nz
  have s0 (h : sign = 0) : sign ≤ 1 := h ▸ by decide
  have fz (h : fund = 0) : fund.toNat = 0 := h ▸ rfl
  have r0' : R = 0 ↔ R.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have key : (fund ≤ if (0 : UInt64) < R then 0 else R) ↔ fund.toNat = 0 := by
    split <;> rename_i h <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
        show (0 : UInt64).toNat = 0 from rfl] at h ⊢ <;> omega
  have key2 (h : fcap < 2 ^ 64) : (fund ≤ if UInt64.ofNat fcap < R then UInt64.ofNat fcap else R) ↔
      fund.toNat ≤ fcap ∧ fund.toNat ≤ R.toNat := by
    have e : (UInt64.ofNat fcap).toNat = fcap := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    split <;> rename_i h <;> simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
        e] at h ⊢ <;> omega
  simp only [key, nz, pd, bd, dl, ne_eq, not_false_iff, true_and, true_implies, false_or,
      Bool.false_eq_true, false_implies]
  by_cases c0 : cfg = 0
  · simp only [c0, not_true, false_implies, and_true, true_implies]; grind
  by_cases rz : R = 0
  · simp only [c0, rz, not_true, false_implies, and_true, true_and, true_implies, not_false_iff]
    have := r0.mp rz; grind
  · simp only [c0, rz, not_false_iff, false_implies, true_implies, true_and]
    by_cases ff : fcap < 2 ^ 64
    · simp only [key2 ff, ff]; grind
    · simp only [ff]; grind

theorem oiCheck_ok (price maxOi : UInt64) : Ok (oiCheck price maxOi) (fun _ => True) ↔
    (maxOi.toNat * price.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat :=
        by
  by_cases h : maxOi = 0
  · subst h; compute_iff [oiCheck]; simp; decide
  · compute_iff [oiCheck]
    have : maxOi > 0 := UInt64.pos_iff_ne_zero.mpr h
    generalize (maxOi.toNat * price.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat = N
    have m : MAX_MKT_NOTIONAL.toNat < 2 ^ 64 := UInt64.toNat_lt _
    have p : POS_SCALE ≠ 0 := by decide
    simp only [this, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', p, ne_eq, not_false_iff, true_and,
        true_implies]
    constructor
    · rintro ⟨a, b⟩; rwa [Nat.mod_eq_of_lt a] at b
    · intro a; exact ⟨by omega, by rw [Nat.mod_eq_of_lt (by omega)]; exact a⟩

/-- `oracleCompute` is the three pieces in order. -/
theorem cut (pre : Market) (slot : UInt64) (ix : ByteArray) (Q : UInt64 × UInt64 × UInt64 → Prop) :
    Ok (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice,
        pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort),
          (pre.kLong, pre.kShort, pre.premiumEwma)) slot) Q ↔
    let price := ixPrice ix
    let sign := ixSign ix; let fund := ixFunding ix; let old := pre.markPrice
    let empty := pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 &&
        pre.rawBasisShort == 0
    let diff := priceDiff ix pre
    let maxOi := if pre.oiLong > pre.oiShort then pre.oiLong else pre.oiShort
    let netLong : Bool :=
      if price > old then fund == 0 || sign != 0 || diff >= fund
      else if old > price then fund != 0 && sign != 0 && diff < fund else sign != 0
    let netDelta : UInt64 :=
      if price > old then if fund == 0 then diff else if sign != 0 then diff + fund else if diff >=
          fund then diff - fund else fund - diff
      else if old > price then if fund == 0 then diff else if sign == 0 then diff + fund else
          if diff >= fund then diff - fund else fund - diff
      else fund
    Ok (Scalar.require (slot > pre.lastOracleSlot) PErr.oracleSameSlot) fun _ =>
    Ok (Scalar.require (price > 0 && price <= MAX_PRICE) PErr.invalidParams) fun _ =>
    Ok (capCheck sign fund pre.lastOracleSlot old pre.maxMoveBps pre.fundingCfg diff empty slot)
        fun _ =>
    Ok (oiCheck price maxOi) fun _ =>
    Ok (move netDelta (if netLong then pre.oiLong else pre.oiShort)
        (if netLong then pre.rawBasisLong else pre.rawBasisShort)
      (if netLong then pre.oiShort else pre.oiLong) (if netLong then pre.rawBasisShort else
          pre.rawBasisLong)) fun gl =>
    Ok (condScalar netLong (Scalar.add pre.kLong gl.1) (Scalar.sub pre.kLong gl.2)) fun kL =>
    Ok (condScalar netLong (Scalar.sub pre.kShort gl.2) (Scalar.add pre.kShort gl.1)) fun kS =>
    Q (kL, kS, oraclePremiumPure empty pre.fundingCfg (slot - pre.lastOracleSlot)
        pre.premiumEwma) := by
  simp only [oracleCompute, move, ok_bind, ok_pure]
  rfl

theorem ok_unit (m : Scalar Unit) (Q : Unit → Prop) : Ok m Q ↔ m.eval = .ok () ∧ Q () :=
  ⟨fun ⟨_, h, q⟩ => ⟨h, q⟩, fun ⟨h, q⟩ => ⟨(), h, q⟩⟩
theorem passes (m : Scalar Unit) : m.eval = .ok () ↔ Ok m fun _ =>
    True := by rw [ok_unit]; exact (and_iff_left trivial).symm

/-- The side and the size, computed with nested tests, are `oracleNet`. -/
theorem net_eq (price old diff fund : UInt64) (sign : UInt8) :
    ((if price > old then fund == 0 || sign != 0 || decide (diff ≥ fund)
      else if old > price then fund != 0 && sign != 0 && decide (diff < fund) else sign != 0) =
          (oracleNet price old diff sign fund).1) ∧
    ((if price > old then if fund == 0 then diff else if sign != 0 then diff + fund else if diff >=
        fund then diff - fund else fund - diff
      else if old > price then if fund == 0 then diff else if sign == 0 then diff + fund else
          if diff >= fund then diff - fund else fund - diff
      else fund) = (oracleNet price old diff sign fund).2) := by
  unfold oracleNet
  constructor <;> grind [UInt64.not_le]

/-- **Op 4's computation succeeds exactly when the rules hold and the results fit, and returns
exactly `KUpdate` and the premium.** -/
theorem oracleCompute_iff (pre : Market) (slot : UInt64) (ix : ByteArray) (kL kS prem : UInt64) :
    (oracleCompute ((ixPrice ix, ixSign ix, ixFunding ix), (pre.lastOracleSlot, pre.markPrice,
        pre.maxMoveBps, pre.fundingCfg),
      (pre.oiLong, pre.oiShort, pre.rawBasisLong, pre.rawBasisShort),
          (pre.kLong, pre.kShort, pre.premiumEwma)) slot).eval = .ok (kL, kS, prem) ↔
    OracleRulesHold slot ix pre ∧ OracleFits slot ix pre ∧
        KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧
      prem = oraclePremiumPure (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 &&
          pre.rawBasisShort == 0)
        pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma := by
  rw [ok_eq, cut]
  simp only [ok_unit]
  simp only [passes (capCheck ..), passes (oiCheck ..), oiCheck_ok, Scalar.eval_ok_require]
  simp only [net_eq, ← netMove.eq_1]
  by_cases later : pre.lastOracleSlot < slot
  case neg => simp [later, OracleRulesHold]
  have capE := capCheck_ok (ixSign ix) (ixFunding ix) pre.lastOracleSlot pre.markPrice
      pre.maxMoveBps pre.fundingCfg (priceDiff ix pre)
    (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0) slot
        later
  simp only at capE
  rw [capE]
  have empty : ((pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 &&
      pre.rawBasisShort == 0) = true) ↔ noPositions pre := by
    simp only [noPositions, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have full : ((pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort ==
      0) = false) ↔ ¬ noPositions pre := by
    rw [← empty, Bool.not_eq_true]
  have cap : pre.markPrice.toNat *
      (if (slot == pre.lastOracleSlot + 1 && decide (pre.maxMoveBps > 1)) =
      true then pre.maxMoveBps >>> 1
      else pre.maxMoveBps).toNat / BPS_DEN.toNat =
          moveCap slot pre := by simp only [moveCap, Bool.and_eq_true, decide_eq_true_eq]
  have mx : (if pre.oiLong > pre.oiShort then pre.oiLong else pre.oiShort).toNat =
      max pre.oiLong.toNat pre.oiShort.toNat := by
    split <;> rename_i h <;> simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt] at h <;> omega
  have p0 : ixPrice ix > 0 ↔ 0 < (ixPrice ix).toNat := UInt64.lt_iff_toNat_lt
  simp only [empty, full, mx, Bool.and_eq_true, decide_eq_true_eq, p0]
  -- the two `k` accumulators
  have side : ∀ (P : UInt64),
      (Ok (move (netMove ix pre).2 (if (netMove ix pre).1 then pre.oiLong else pre.oiShort)
        (if (netMove ix pre).1 then pre.rawBasisLong else pre.rawBasisShort)
            (if (netMove ix pre).1 then pre.oiShort else pre.oiLong)
        (if (netMove ix pre).1 then pre.rawBasisShort else pre.rawBasisLong)) fun gl =>
      Ok (condScalar (netMove ix pre).1 (Scalar.add pre.kLong gl.1) (Scalar.sub pre.kLong gl.2))
          fun a =>
      Ok (condScalar (netMove ix pre).1 (Scalar.sub pre.kShort gl.2) (Scalar.add pre.kShort gl.1))
          fun b =>
      (a, b, P) = (kL, kS, prem)) ↔
      ((netMove ix pre).2 ≠ 0 → (netMove ix pre).2.toNat * K_SCALE.toNat < 2 ^ 64 ∧
        if (netMove ix pre).1 then
          pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat
              ((netMove ix pre).2.toNat * K_SCALE.toNat) < 2 ^ 64 ∧
          lossK pre.oiShort.toNat pre.rawBasisShort.toNat ((netMove ix pre).2.toNat *
              K_SCALE.toNat) ≤ pre.kShort.toNat
        else
          pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat
              ((netMove ix pre).2.toNat * K_SCALE.toNat) < 2 ^ 64 ∧
          lossK pre.oiLong.toNat pre.rawBasisLong.toNat ((netMove ix pre).2.toNat * K_SCALE.toNat) ≤
              pre.kLong.toNat) ∧
      KUpdate pre (netMove ix pre).1 (netMove ix pre).2 kL kS ∧ prem = P := by
    intro P
    generalize netMove ix pre = net
    obtain ⟨b, d⟩ := net
    rw [move_ok]
    by_cases d0 : d = 0
    · subst d0
      cases b <;> simp [KUpdate, ok_cond, ok_add, ok_sub, and_assoc, eq_comm,
          UInt64.toNat_lt pre.kLong, UInt64.toNat_lt pre.kShort]
    have credit (k r : UInt64) (G : Nat) (hG : G < 2 ^ 64) (f : k.toNat + G < 2 ^ 64) : k +
        UInt64.ofNat G = r ↔ r.toNat = k.toNat + G := by
      rw [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hG,
          Nat.mod_eq_of_lt f, eq_comm]
    have debit (k r : UInt64) (L : Nat) (f : L ≤ k.toNat) : k - UInt64.ofNat L = r ↔ r.toNat =
        k.toNat - L := by
      have hL := Nat.lt_of_le_of_lt f k.toNat_lt
      have e : (UInt64.ofNat L).toNat = L := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hL]
      rw [← UInt64.toNat_inj, MathAuto.toNat_sub_eq (by rwa [e]), e, eq_comm]
    have small (G : Nat) (hG : G < 2 ^ 64) : (UInt64.ofNat G).toNat =
        G := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hG]
    cases b <;>
    · simp only [KUpdate, d0, ok_cond, ok_add, ok_sub, ite_false, ite_true, Bool.false_eq_true,
          Bool.true_eq_false, ne_eq, not_false_iff, true_implies, false_implies,
        true_and, and_true, Prod.mk.injEq, UInt64.le_iff_toNat_le]
      have kl := pre.kLong.toNat_lt
      have ks := pre.kShort.toNat_lt
      generalize gainK _ _ _ = G
      generalize lossK _ _ _ = L
      constructor
      · rintro ⟨h1, h2, h3, h⟩
        rw [small G h2, small L h3] at h
        grind
      · rintro ⟨⟨h1, h2, h3⟩, h⟩
        have h4 : G < 2 ^ 64 := by omega
        have h5 : L < 2 ^ 64 := by omega
        rw [small G h4, small L h5]
        grind
  rw [side]
  simp only [OracleRulesHold, OracleFits]
  constructor
  · grind
  · grind

end Percolator.Core.Proofs
