import Percolator.Audit.OpOutcome

/-!
# Op 4: the oracle rules in the shape of the program's code

Definitions only. `OpOutcomeOracleGenerated` proves that `oracleCompute` succeeds exactly when they
hold. `OpOutcomeOracleRules` proves that the rules in the Audit file say the same.
-/
namespace Percolator.Core.Proofs.Flat
open Percolator.Core.Audit LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch
open LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl

/-! ### The rules in the shape of the code -/
/-- The side that gains (`true` = long) and the size of the combined price and funding move. -/
def oracleNet (newPrice oldPrice diff : UInt64) (fundSign : UInt8) (fundE6 : UInt64) :
    Bool × UInt64 :=
  if newPrice > oldPrice then
    if fundE6 == 0 then (true, diff)
    else if fundSign != 0 then (true, diff + fundE6)
    else if diff >= fundE6 then (true, diff - fundE6)
    else (false, fundE6 - diff)
  else if oldPrice > newPrice then
    if fundE6 == 0 then (false, diff)
    else if fundSign == 0 then (false, diff + fundE6)
    else if diff >= fundE6 then (false, diff - fundE6)
    else (true, fundE6 - diff)
  else (fundSign != 0, fundE6)

/-- Credit of the winning side, rounded down. -/
def gainK (oiW rW dK : Nat) : Nat := if rW = 0 ∨ rW ≤ oiW then dK else oiW * dK / rW
/-- Debit of the losing side, rounded up. -/
def lossK (oiL rL dK : Nat) : Nat := if rL = 0 then dK else (oiL * dK + rL - 1) / rL

/-- Exact `kLong` / `kShort` after a move of `netDelta` in favour of `netLong`. -/
def KUpdate (pre : Market) (netLong : Bool) (netDelta kL kS : UInt64) : Prop :=
  let dK := netDelta.toNat * K_SCALE.toNat
  (netDelta = 0 → kL = pre.kLong ∧ kS = pre.kShort) ∧
  (netDelta ≠ 0 → netLong = true →
    kL.toNat = pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    kS.toNat = pre.kShort.toNat - lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat) ∧
  (netDelta ≠ 0 → netLong = false →
    kS.toNat = pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK ∧
    kL.toNat = pre.kLong.toNat - lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ∧
    lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat)

section Op4
variable (slot : UInt64) (ix : ByteArray) (pre : Market)
def priceDiff : UInt64 :=
  if ixPrice ix ≥ pre.markPrice then ixPrice ix - pre.markPrice else pre.markPrice - ixPrice ix
def noPositions : Prop :=
  pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0
def netMove := oracleNet (ixPrice ix) pre.markPrice (priceDiff ix pre) (ixSign ix) (ixFunding ix)
/-- Largest move of price plus funding in one update; half of it when the last update was in the
slot before. -/
def moveCap : Nat := pre.markPrice.toNat *
  (if slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
    else pre.maxMoveBps).toNat / BPS_DEN.toNat

/-- The conditions. -/
def OracleRulesHold : Prop :=
  pre.lastOracleSlot < slot ∧ 0 < (ixPrice ix).toNat ∧ ixPrice ix ≤ MAX_PRICE ∧
  (noPositions pre → ixSign ix = 0 ∧ ixFunding ix = 0) ∧
  (pre.fundingCfg = 0 → ixSign ix = 0 ∧ ixFunding ix = 0) ∧
  (¬ noPositions pre → (priceDiff ix pre).toNat + (ixFunding ix).toNat ≤ moveCap slot pre ∧
    (pre.fundingCfg ≠ 0 → ixSign ix ≤ 1)) ∧
  (¬ noPositions pre ∧ pre.fundingCfg ≠ 0 →
    (ixFunding ix).toNat ≤
      oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot))

/-- The remaining reasons to fail: the open-interest limit at the new price, and results that do not
fit 64 bits. -/
def OracleFits : Prop :=
  let dK := (netMove ix pre).2.toNat * K_SCALE.toNat
  let maxOi := max pre.oiLong.toNat pre.oiShort.toNat
  (maxOi * (ixPrice ix).toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat ∧
  (¬ noPositions pre → moveCap slot pre < 2 ^ 64 ∧
    (pre.fundingCfg ≠ 0 → (priceDiff ix pre).toNat < moveCap slot pre →
      oracleFundingCap pre.markPrice pre.fundingCfg (slot - pre.lastOracleSlot) < 2 ^ 64)) ∧
  ((netMove ix pre).2 ≠ 0 → dK < 2 ^ 64 ∧
    if (netMove ix pre).1 then
      pre.kLong.toNat + gainK pre.oiLong.toNat pre.rawBasisLong.toNat dK < 2 ^ 64 ∧
      lossK pre.oiShort.toNat pre.rawBasisShort.toNat dK ≤ pre.kShort.toNat
    else
      pre.kShort.toNat + gainK pre.oiShort.toNat pre.rawBasisShort.toNat dK < 2 ^ 64 ∧
      lossK pre.oiLong.toNat pre.rawBasisLong.toNat dK ≤ pre.kLong.toNat)

/-- The effect: these five fields move by these amounts, and the rest of the
record stays. -/
def OracleEffect (post : Market) : Prop :=
  KUpdate pre (netMove ix pre).1 (netMove ix pre).2 post.kLong post.kShort ∧
  post = { pre with
    kLong := post.kLong, kShort := post.kShort, markPrice := ixPrice ix, lastOracleSlot := slot
    premiumEwma := oraclePremiumPure
      (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
      pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma }
end Op4

/-- The rules as the theorems `oracle_funding_and_snap_rule` and
`handleUpdateOracle_funding_and_snap` stated them before ca1d7ab removed them. Here `s.slot` is
`slot`, and reads of `s` at `ix.ptr + i` are reads of `ix` at `i`. -/
def OracleRules (slot : UInt64) (ix : ByteArray) (pre post : Market) : Prop :=
  let price := byteArrayReadU64 ix 1
  let sign := byteArrayRead ix 9
  let funding := byteArrayReadU64 ix 10
  let diff := if price ≥ pre.markPrice then price - pre.markPrice else pre.markPrice - price
  let empty := pre.oiLong = 0 ∧ pre.oiShort = 0 ∧ pre.rawBasisLong = 0 ∧ pre.rawBasisShort = 0
  let net := oracleNet price pre.markPrice diff sign funding
  let premium := oraclePremiumPure
    (pre.oiLong == 0 && pre.oiShort == 0 && pre.rawBasisLong == 0 && pre.rawBasisShort == 0)
    pre.fundingCfg (slot - pre.lastOracleSlot) pre.premiumEwma
  let fundingRateCap := pre.markPrice.toNat *
      (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 *
        min (slot - pre.lastOracleSlot).toNat 720000) /
      (POS_SCALE.toNat * SLOTS_PER_8H.toNat)
  pre.lastOracleSlot < slot ∧ 0 < price.toNat ∧ price ≤ MAX_PRICE ∧
    post.markPrice = price ∧ post.lastOracleSlot = slot ∧
    (empty → sign = 0 ∧ funding = 0) ∧ (pre.fundingCfg = 0 → sign = 0 ∧ funding = 0) ∧
    (¬ empty → diff.toNat + funding.toNat ≤ pre.markPrice.toNat *
      (if slot == pre.lastOracleSlot + 1 ∧ pre.maxMoveBps > 1 then pre.maxMoveBps >>> 1
        else pre.maxMoveBps).toNat / BPS_DEN.toNat ∧ (pre.fundingCfg ≠ 0 → sign ≤ 1)) ∧
    (¬ empty ∧ pre.fundingCfg ≠ 0 → funding.toNat ≤ fundingRateCap) ∧
    KUpdate pre net.1 net.2 post.kLong post.kShort ∧
    { post with
      kLong := pre.kLong, kShort := pre.kShort, markPrice := pre.markPrice
      lastOracleSlot := pre.lastOracleSlot } =
        { pre with premiumEwma := premium }

end Percolator.Core.Proofs.Flat
