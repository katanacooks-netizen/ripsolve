import Percolator.Verify.Ripsolve
namespace Percolator.Verify.Products
theorem wrong {a b c d e f : Nat} (h : a * d ≤ c * b) (g : c * f ≤ e * d) : a * f ≤ e * b := by ripsolve
end Percolator.Verify.Products
