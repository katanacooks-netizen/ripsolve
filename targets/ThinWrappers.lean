import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.Withdraw
/-! The ways to write a run of a computation: by its public name, with the record written out, with one name for the result, and "it succeeds". -/
namespace Percolator.Verify.ThinWrappers
open Percolator.Core.Impl
/-- By the public name. -/
theorem by_name {r : WithdrawRead} {x y z : UInt64} (h : (withdrawCompute r).eval = .ok (x, y, z)) : r.amount.toNat ≤ r.freeCap.toNat := by ripsolve
/-- The record written out, its specification. -/
theorem written_out {amt fc l t tc vb : UInt64} {d b : UInt8} {x y z : UInt64}
    (h : (withdrawComputeSpec (⟨amt, fc, l, t, tc, vb, d, b⟩ : WithdrawRead)).eval = .ok (x, y, z)) : amt.toNat ≤ fc.toNat ∧ x.toNat = fc.toNat - amt.toNat := by ripsolve
/-- The record written out, the public name. -/
theorem written_out_name {amt fc l t tc vb : UInt64} {d b : UInt8} {x y z : UInt64}
    (h : (withdrawCompute ⟨amt, fc, l, t, tc, vb, d, b⟩).eval = .ok (x, y, z)) : amt.toNat ≤ fc.toNat := by ripsolve
/-- One name for the result. -/
theorem one_result {r : WithdrawRead} {p : UInt64 × UInt64 × UInt64} (h : (withdrawCompute r).eval = .ok p) :
    p.1.toNat = r.freeCap.toNat - r.amount.toNat ∧ p.2.2.toNat = r.vaultBal.toNat - r.amount.toNat := by ripsolve
/-- It succeeds, with this result. -/
theorem succeeds {r : WithdrawRead} (h : r.amount.toNat ≤ r.freeCap.toNat) (h2 : r.freeCap.toNat - r.amount.toNat + r.lockedMm.toNat < 2 ^ 64)
    (h3 : r.totalIm.toNat ≤ r.freeCap.toNat - r.amount.toNat + r.lockedMm.toNat) (h4 : r.amount.toNat ≤ r.totCap.toNat) (h5 : r.amount.toNat ≤ r.vaultBal.toNat) :
    (withdrawCompute r).eval = .ok (r.freeCap - r.amount, r.totCap - r.amount, r.vaultBal - r.amount) := by ripsolve
end Percolator.Verify.ThinWrappers
