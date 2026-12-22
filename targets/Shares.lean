import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
import Percolator.Core.Audit.WindDown
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.AbstractIncentivesSpecs
import Percolator.Core.Audit.LiquidateDsl
/-! Shares rounded down and up, their order, and the caps built from them. -/
namespace Percolator.Verify.Shares
open Percolator Percolator.Core.Impl Percolator.Core.Audit Percolator.InsuranceModule
theorem close_cap {b oi raw : UInt64} (h : b ≤ raw) : legCloseCapNat b oi raw ≤ oi.toNat := by ripsolve
theorem close_cap_mono {b c oi raw : UInt64} (h : b ≤ c) : legCloseCapNat b oi raw ≤ legCloseCapNat c oi raw := by ripsolve
theorem close_cap_mono_oi {b oi oj raw : UInt64} (h : oi ≤ oj) : legCloseCapNat b oi raw ≤ legCloseCapNat b oj raw := by ripsolve
theorem adl_one {oi raw : UInt64} : deriveAdlNat oi raw ≤ ADL_ONE.toNat := by ripsolve
theorem mint_mono {total nav a b : Nat} (h : a ≤ b) : insDepositMintNat total nav a ≤ insDepositMintNat total nav b := by ripsolve
theorem pay_mono {s t cash total : Nat} (h : s ≤ t) : insWithdrawPayoutNat s cash total ≤ insWithdrawPayoutNat t cash total := by ripsolve
theorem pay_mono_cash {s c d total : Nat} (h : c ≤ d) : insWithdrawPayoutNat s c total ≤ insWithdrawPayoutNat s d total := by ripsolve
theorem ceil_cap {b oi raw : Nat} (h : b ≤ raw) : TypedAdlSafety.effQtyCeilNat b oi raw ≤ oi := by ripsolve
theorem ceil_raw {b oi raw : Nat} : TypedAdlSafety.effQtyCeilNat b oi raw ≤ b := by ripsolve
theorem ceil_mono {b c oi raw : Nat} (h : b ≤ c) : TypedAdlSafety.effQtyCeilNat b oi raw ≤ TypedAdlSafety.effQtyCeilNat c oi raw := by ripsolve
theorem floor_ceil {b oi raw : UInt64} : legCloseCapNat b oi raw ≤ TypedAdlSafety.effQtyCeilNat b.toNat oi.toNat raw.toNat := by ripsolve
theorem ceil_floor {b oi raw : UInt64} : TypedAdlSafety.effQtyCeilNat b.toNat oi.toNat raw.toNat ≤ legCloseCapNat b oi raw + 1 := by ripsolve
theorem ceil_need {b oi raw : Nat} (h : oi ≤ raw) (hr : 0 < raw) : b * oi ≤ TypedAdlSafety.effQtyCeilNat b oi raw * raw := by ripsolve
theorem fee_le {a bps : Nat} (h : bps ≤ 10000) : AbstractIncentivesSpecs.targetEpochCapNat a bps ≤ a := by ripsolve
theorem fee_mono {a b bps : Nat} (h : a ≤ b) : AbstractIncentivesSpecs.targetEpochCapNat a bps ≤ AbstractIncentivesSpecs.targetEpochCapNat b bps := by ripsolve
theorem epoch_cap {i r t bps e : Nat} (h : bps ≤ 10000) : AbstractIncentivesSpecs.effectiveEpochMintNat i r t bps e ≤ t := by ripsolve
theorem epoch_split {i r t bps e v w : Nat} (h : bps ≤ 10000) (hw : v + w ≤ 10000) :
    AbstractIncentivesSpecs.targetEpochCapNat (AbstractIncentivesSpecs.effectiveEpochMintNat i r t bps e) v +
      AbstractIncentivesSpecs.targetEpochCapNat (AbstractIncentivesSpecs.effectiveEpochMintNat i r t bps e) w ≤ t := by ripsolve
theorem liq_ceil {m : Market} {side : UInt8} {b : UInt64} : liqEffQtyCeilNat m side b ≤ b.toNat := by ripsolve
theorem liq_mono {m : Market} {side : UInt8} {b c : UInt64} (h : b ≤ c) : liqEffQtyCeilNat m side b ≤ liqEffQtyCeilNat m side c := by ripsolve
theorem ceil_u64 {a b d : UInt64} (hd : 0 < d) (h : a ≤ d) : ceilDiv (a.toNat * b.toNat) d.toNat ≤ b.toNat := by ripsolve
end Percolator.Verify.Shares
