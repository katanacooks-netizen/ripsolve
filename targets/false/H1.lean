import Percolator.Verify.Ripsolve
namespace Percolator.Core.Audit
theorem single_winner_haircut_le {c num den : Nat} (hc : c ≤ den) (hnd : num ≤ den) :
    c - c * num / den ≤ den - num - 1 ∧
    c * num / den ≤ c ∧
    (num = den → c * num / den = c) := by ripsolve
end Percolator.Core.Audit
