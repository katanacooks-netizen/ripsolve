import Kit
import OpOutcome
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith Percolator Percolator.Core.Impl Ripsolve
def oiCheck (price maxOi : UInt64) : Scalar Unit :=
  condScalar (maxOi > 0) (do
    Scalar.require ((← mulDivCeil maxOi price POS_SCALE) <= MAX_MKT_NOTIONAL) PErr.oiLimitExceeded) (Scalar.pure ())
def move (netDelta oiW rW oiL rL : UInt64) : Scalar (UInt64 × UInt64) := do
  let dK ← condScalar (netDelta > 0) (checkedMul netDelta K_SCALE Err.arithmeticOverflow) (Scalar.pure 0)
  let g ← condScalar (netDelta == 0) (Scalar.pure 0) (condScalar (rW == 0 || oiW >= rW) (Scalar.pure dK) (Scalar.mulDiv oiW dK rW))
  let l ← condScalar (netDelta == 0) (Scalar.pure 0) (condScalar (rL == 0) (Scalar.pure dK) (mulDivCeil oiL dK rL))
  return (g, l)
theorem oi (price maxOi : UInt64) : Ok (oiCheck price maxOi) (fun _ => True) ↔
    (maxOi.toNat * price.toNat + POS_SCALE.toNat - 1) / POS_SCALE.toNat ≤ MAX_MKT_NOTIONAL.toNat := by
  compute_iff [oiCheck]
  simp only [u64_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', gt_iff_lt, ne_eq, show POS_SCALE.toNat = 1000000 from rfl, show MAX_MKT_NOTIONAL.toNat = 100000000000000000 from rfl, show (0:UInt64).toNat = 0 from rfl]
  have z : maxOi.toNat = 0 → maxOi.toNat * price.toNat = 0 := fun h => by rw [h, Nat.zero_mul]
  omega
theorem mv (d oiW rW oiL rL : UInt64) {Q : UInt64 × UInt64 → Prop} : Ok (move d oiW rW oiL rL) Q ↔ True := by
  compute_iff [move]
  simp only [u64_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', gt_iff_lt, ne_eq, show K_SCALE.toNat = 10000 from rfl, show (0:UInt64).toNat = 0 from rfl]
  trace_state
  sorry
end Percolator.Core.Audit
