import Percolator.Verify.Ripsolve
/-! `by ripsolve` on side conditions inside proofs written by hand. -/
namespace Percolator.Verify.Subgoals
open LeanSVM LeanSVM.Verify
/-- Skeleton by hand; ripsolve closes the parts. The last fact in reach is about memory, not numbers. -/
theorem span {p off : UInt64} {s t : SvmState} (h : p.toNat + 896 < 2 ^ 64) (ho : off.toNat ≤ 888) (hs : 40 ≤ s.stackSp.toNat)
    (hSt : s.stackSp.toNat ≤ t.stackSp.toNat + 40) (hm : ∀ x, t.mem x = s.mem x) :
    (p + off).toNat = p.toNat + off.toNat ∧ (∀ a : UInt64, a.toNat < p.toNat → t.mem a = s.mem a) ∧ s.stackSp.toNat - 40 ≤ t.stackSp.toNat ∧
      ∀ q : UInt64, q.toNat + 8 ≤ (p + off).toNat ∨ (p + off).toNat + 8 ≤ q.toNat → q ≠ p + off := by
  have e : (p + off).toNat = p.toNat + off.toNat := by ripsolve
  refine ⟨e, fun a _ => hm a, by ripsolve, fun q hq => ?_⟩
  · by ripsolve
/-- The proof at one place occurs in the type of a later fact. -/
theorem index (l : List UInt64) (h : 3 ≤ l.length) (big : ∀ (i : Nat) (k : i < l.length), 7 ≤ (l[i]'k).toNat) :
    12 ≤ (l[1]'(by omega)).toNat + (l[2]'(by omega)).toNat := by
  have a := big 1 (by ripsolve)
  have b := big 2 (by ripsolve)
  by ripsolve
end Percolator.Verify.Subgoals
