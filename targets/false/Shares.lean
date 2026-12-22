import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
import Percolator.Core.Audit.WindDown
import Percolator.Verify.TypedAdlSafety
import Percolator.Verify.AbstractIncentivesSpecs
import Percolator.Core.Audit.LiquidateDsl
/-! One false variant of every shape in targets/Shares.lean; each must be refused with inputs. -/
namespace Percolator.Verify.Shares
open Percolator Percolator.Core.Impl Percolator.Core.Audit Percolator.InsuranceModule
theorem close_cap {b oi raw : UInt64} (h : b.toNat ≤ raw.toNat + 1) : legCloseCapNat b oi raw ≤ oi.toNat := by ripsolve
theorem close_cap_mono {b c oi raw : UInt64} (h : b < c) : legCloseCapNat b oi raw < legCloseCapNat c oi raw := by ripsolve
theorem adl_one {oi raw : UInt64} : deriveAdlNat oi raw < ADL_ONE.toNat := by ripsolve
theorem mint_mono {total nav a b : Nat} (h : a < b) : insDepositMintNat total nav a < insDepositMintNat total nav b := by ripsolve
theorem ceil_cap {b oi raw : Nat} (h : b ≤ raw) : TypedAdlSafety.effQtyCeilNat b oi raw < oi + 1 - b / raw := by ripsolve
theorem ceil_floor {b oi raw : UInt64} : TypedAdlSafety.effQtyCeilNat b.toNat oi.toNat raw.toNat ≤ legCloseCapNat b oi raw := by ripsolve
theorem epoch_split {i r t bps e v w : Nat} (h : bps ≤ 10000) (hw : v + w ≤ 10001) :
    AbstractIncentivesSpecs.targetEpochCapNat (AbstractIncentivesSpecs.effectiveEpochMintNat i r t bps e) v +
      AbstractIncentivesSpecs.targetEpochCapNat (AbstractIncentivesSpecs.effectiveEpochMintNat i r t bps e) w ≤ t := by ripsolve
theorem liq_mono {m : Market} {side : UInt8} {b c : UInt64} : liqEffQtyCeilNat m side b ≤ liqEffQtyCeilNat m side c := by ripsolve
theorem ceil_u64 {a b d : UInt64} (hd : 0 < d) (h : a.toNat ≤ d.toNat + 1) : ceilDiv (a.toNat * b.toNat) d.toNat ≤ b.toNat := by ripsolve
/-- targets/rows/InsMin.lean without the least number of shares -/
theorem ins_min {cash total amount : Nat} (hTotal : 0 < total) (hNav : 0 < cash) :
    1000 * amount / 1001 ≤ insWithdrawPayoutNat (insDepositMintNat total cash amount) (cash + amount) (total + insDepositMintNat total cash amount) := by ripsolve
end Percolator.Verify.Shares
