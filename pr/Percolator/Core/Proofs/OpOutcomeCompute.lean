import LeanSVM.Verify.DslBranch
import LeanSVM.Verify.DslArith

/-!
# A checked computation as one formula over exact numbers

It names no program.
-/
namespace Percolator.Core.Proofs.OpOutcomeLib
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith

/-- `m` succeeds, and its result satisfies `Q`. -/
def Ok {α : Type} (m : Scalar α) (Q : α → Prop) : Prop := ∃ a, m.eval = .ok a ∧ Q a

variable {α β : Type} {Q : α → Prop}
theorem ok_eq (m : Scalar α) (r : α) : m.eval = .ok r ↔ Ok m (· = r) :=
  ⟨fun h => ⟨r, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩
theorem ok_pure (a : α) : Ok (Pure.pure a : Scalar α) Q ↔ Q a := by simp [Ok, Scalar.eval_ok_pure]
theorem ok_pure' (a : α) : Ok (Scalar.pure a : Scalar α) Q ↔ Q a := ok_pure a
theorem ok_bind (m : Scalar β) (f : β → Scalar α) : Ok (m >>= f) Q ↔ Ok m fun b => Ok (f b) Q := by
  simp only [Ok, Scalar.eval_ok_bind]
  exact ⟨fun ⟨a, ⟨b, h, g⟩, q⟩ => ⟨b, h, a, g, q⟩, fun ⟨b, h, a, g, q⟩ => ⟨a, ⟨b, h, g⟩, q⟩⟩
theorem ok_require (b : Bool) (e : UInt64) {Q : Unit → Prop} : Ok (Scalar.require b e) Q ↔ b =
    true ∧ Q () := by
  simp only [Ok, Scalar.eval_ok_require]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩
theorem ok_cond (c : Bool) (m n : Scalar α) : Ok (condScalar c m n) Q ↔ (c = true → Ok m Q) ∧
    (c = false → Ok n Q) := by
  cases c <;> simp [Ok, condScalar]
theorem ok_test {p : Prop} [Decidable p] (m : Scalar α) (a : α) (e : UInt64) (h : m.eval =
    if p then .ok a else .error e) :
    Ok m Q ↔ p ∧ Q a := by
  simp only [Ok, h, succeeds_test]
  exact ⟨fun ⟨_, ⟨hp, rfl⟩, q⟩ => ⟨hp, q⟩, fun ⟨hp, q⟩ => ⟨a, ⟨hp, rfl⟩, q⟩⟩
/-- A conditional check in the middle: what follows is stated once. -/
theorem ok_cond_unit (c : Bool) (m n : Scalar Unit) {Q : Unit → Prop} : Ok (condScalar c m n) Q ↔
    ((c = true → Ok m fun _ => True) ∧ (c = false → Ok n fun _ => True)) ∧ Q () := by
  have u (m : Scalar Unit) : Ok m Q ↔ Ok m (fun _ => True) ∧ Q () :=
    ⟨fun ⟨_, h, q⟩ => ⟨⟨(), h, trivial⟩, q⟩, fun ⟨⟨_, h, _⟩, q⟩ => ⟨(), h, q⟩⟩
  cases c
  · simp only [ok_cond, Bool.false_eq_true, false_implies, true_and, forall_const]; exact u n
  · simp only [ok_cond, Bool.true_eq_false, false_implies, and_true, forall_const]; exact u m
variable {Q : UInt64 → Prop}
theorem ok_add (a b : UInt64) : Ok (Scalar.add a b) Q ↔ a.toNat + b.toNat < 2 ^ 64 ∧ Q (a + b) :=
    ok_test _ _ _ rfl
theorem ok_sub (a b : UInt64) : Ok (Scalar.sub a b) Q ↔ b ≤ a ∧ Q (a - b) := ok_test _ _ _ rfl
theorem ok_mul (a b e : UInt64) : Ok (checkedMul a b e) Q ↔ a.toNat * b.toNat < 2 ^ 64 ∧
    Q (a * b) := ok_test _ _ _ rfl
theorem ok_mulDiv (a b d : UInt64) : Ok (Scalar.mulDiv a b d) Q ↔
    (d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64) ∧ Q (.ofNat (a.toNat * b.toNat / d.toNat)) :=
        ok_test _ _ _ rfl
theorem ok_mulDivCeil (a b d : UInt64) : Ok (mulDivCeil a b d) Q ↔
    (d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64) ∧
      Q (.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat)) := ok_test _ _ _ rfl

/-- Turn `(compute ..).eval = .ok r` into one formula. -/
macro "compute_iff" "[" ds:ident,* "]" : tactic => `(tactic|
  simp only [$[$ds:ident],*, ok_eq, ok_bind, ok_pure, ok_pure', ok_require, ok_cond_unit, ok_cond,
      and_true, implies_true, ok_add, ok_sub, ok_mul, ok_mulDiv, ok_mulDivCeil,
    Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_iff_eq,
        bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, beq_eq_false_iff_ne,
    UInt64.toNat_ofNat'])

end Percolator.Core.Proofs.OpOutcomeLib
