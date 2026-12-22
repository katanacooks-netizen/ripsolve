import Percolator.Verify.Ripsolve
/-! Wrong side conditions inside proofs written by hand: each is refused at its place. -/
namespace Percolator.Verify.SubgoalsFalse
theorem wraps {p off : UInt64} (h : p.toNat + 896 < 2 ^ 64) : (p + off).toNat = p.toNat + off.toNat ∧ True := by
  refine ⟨?_, trivial⟩
  · by ripsolve
theorem below {a b sp : UInt64} (h : 40 ≤ sp.toNat) (k : a.toNat ≤ sp.toNat) : a.toNat ≤ sp.toNat - 40 ∧ b = b := by
  have e : a.toNat ≤ sp.toNat - 40 := by ripsolve
  exact ⟨e, rfl⟩
end Percolator.Verify.SubgoalsFalse
