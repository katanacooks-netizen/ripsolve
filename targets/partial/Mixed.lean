-- expect: ok good; false wrong; invalid typo; UNSUPPORTED opaque_one; ok skeleton:16; ok half:21; gap rests; open uses_open
import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.Mixed
open Percolator.Core.Impl
/-- fine; `by ripsolve` in a comment is not a place -/
theorem good {a b : Nat} (h : a ≤ b) : a / 2 ≤ b := by ripsolve
theorem byhand_open (p q : Nat) : p * q = q * p := by
  sorry
theorem wrong {a b : UInt64} : a.toNat ≤ b.toNat := by ripsolve
theorem typo {a : Nat} : a ≤ aa := by ripsolve
theorem opaque_one (f : Nat → Nat) (h : ∀ x, f x = 0) : f 3 = 0 := by ripsolve
theorem skeleton {a b c : Nat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b ∧ a * c ≤ b * c ∧ a = a := by
  have k : a / c ≤ a := by ripsolve
  refine ⟨?_, ?_, rfl⟩
  · by ripsolve
  · have m : a * c ≤ b * c := by ripsolve
    exact m
theorem half {a b c : Nat} (h : a ≤ b) : a ≤ b + c ∧ a = b := by
  constructor
  · by ripsolve
  · sorry
theorem uses_open (p q : Nat) : p * q ≤ q * p := by
  have := byhand_open p q
  exact Nat.le_of_eq this
/-- True, but only with a theorem that has no proof. -/
theorem rests (p q : Nat) (h : p * q = 3) : q * p = 3 ∧ p = p := by
  have k := byhand_open p q
  exact ⟨by ripsolve, rfl⟩
end Percolator.Verify.Mixed
