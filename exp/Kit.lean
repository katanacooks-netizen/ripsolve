import RipsolveCompute
/-! Once-only library: a checked computation as conditions plus a value, and 64-bit formulas over natural numbers. It knows no program. -/
namespace Ripsolve
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslBranch LeanSVM.Verify.DslArith
/-- `m` succeeds exactly when `P` holds, and then returns `v`. Grows with the length of `m`, not with its paths. -/
def Has {α : Type} (m : Scalar α) (P : Prop) (v : α) : Prop := ∀ Q : α → Prop, Ok m Q ↔ P ∧ Q v
variable {α β : Type}
theorem Has.eval {m : Scalar α} {P : Prop} {v : α} (h : Has m P v) (r : α) : m.eval = .ok r ↔ P ∧ v = r := (ok_eq m r).trans (h _)
theorem has_pure (a : α) : Has (Pure.pure a : Scalar α) True a := fun _ => by rw [ok_pure, true_and]
theorem has_pure' (a : α) : Has (Scalar.pure a : Scalar α) True a := has_pure a
theorem has_bind {m : Scalar β} {f : β → Scalar α} {P R : Prop} {v : β} {w : α} (h : Has m P v) (g : Has (f v) R w) :
    Has (m >>= f) (P ∧ R) w := fun Q => by rw [ok_bind, h, g, and_assoc]
theorem has_cond {c : Bool} {m n : Scalar α} {P R : Prop} {v w : α} (h : Has m P v) (g : Has n R w) :
    Has (condScalar c m n) ((c = true → P) ∧ (c = false → R)) (if c = true then v else w) := fun Q => by
  rw [ok_cond, h, g]; cases c <;> simp
theorem has_cond_unit {c : Bool} {m n : Scalar Unit} {P R : Prop} (h : Has m P ()) (g : Has n R ()) :
    Has (condScalar c m n) ((c = true → P) ∧ (c = false → R)) () := has_cond h g
theorem has_require (b : Bool) (e : UInt64) : Has (Scalar.require b e) (b = true) () := fun _ => ok_require b e
theorem has_add (a b : UInt64) : Has (Scalar.add a b) (a.toNat + b.toNat < 2 ^ 64) (a + b) := fun _ => ok_add a b
theorem has_sub (a b : UInt64) : Has (Scalar.sub a b) (b ≤ a) (a - b) := fun _ => ok_sub a b
theorem has_mul (a b e : UInt64) : Has (checkedMul a b e) (a.toNat * b.toNat < 2 ^ 64) (a * b) := fun _ => ok_mul a b e
theorem has_mulDiv (a b d : UInt64) : Has (Scalar.mulDiv a b d) (d ≠ 0 ∧ a.toNat * b.toNat / d.toNat < 2 ^ 64)
    (.ofNat (a.toNat * b.toNat / d.toNat)) := fun _ => ok_mulDiv a b d
theorem has_mulDivCeil (a b d : UInt64) : Has (mulDivCeil a b d) (d ≠ 0 ∧ (a.toNat * b.toNat + d.toNat - 1) / d.toNat < 2 ^ 64)
    (.ofNat ((a.toNat * b.toNat + d.toNat - 1) / d.toNat)) := fun _ => ok_mulDivCeil a b d
/-- Find the conditions and the value of a computation. -/
macro "has_rule" : tactic => `(tactic| repeat (first
  | exact has_pure _ | exact has_pure' _ | exact has_require _ _ | exact has_add _ _ | exact has_sub _ _ | exact has_mul _ _ _
  | exact has_mulDiv _ _ _ | exact has_mulDivCeil _ _ _ | apply has_bind | apply has_cond_unit | apply has_cond))

theorem u64_eq (a b : UInt64) : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
theorem u8_eq (a b : UInt8) : a = b ↔ a.toNat = b.toNat := UInt8.toNat_inj.symm
theorem u64_sub (a b : UInt64) : (a - b).toNat = if b.toNat ≤ a.toNat then a.toNat - b.toNat else 2 ^ 64 + a.toNat - b.toNat := by
  have := a.toNat_lt; have := b.toNat_lt
  rw [UInt64.toNat_sub]; split <;> omega
theorem u64_ite (c : Prop) [Decidable c] (a b : UInt64) : (if c then a else b).toNat = if c then a.toNat else b.toNat := by split <;> rfl
end Ripsolve
