import AdapterCall
import Percolator.Oracles.Proofs.OraclesCpiBound
import Percolator.Oracles.Proofs.OracleAdapterCommon
/-! # What a crank keeps around its one call -/
namespace Percolator.Core.Audit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.CpiCommitAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Impl Percolator.Audit Percolator.Oracles.Proofs

/-- On success the state after `m` is `R`-related to the state before. -/
def Keeps (R : SvmState → SvmState → Prop) {α : Type} (m : SolanaM α) : Prop := ∀ s r t, m s = .ok r t → R s t

/-- On success `m` ran the call `C` once, and kept `R` before and after it. -/
def Reaches (R C : SvmState → SvmState → Prop) {α : Type} (m : SolanaM α) : Prop :=
  ∀ s r t, m s = .ok r t → ∃ a b, R s a ∧ C a b ∧ R b t

/-- Host fields that no step of an adapter changes. -/
structure HostEq (s t : SvmState) : Prop where
  handler : t.cpiHandler = s.cpiHandler
  slot : t.slot = s.slot
  privileges : t.callerSlotPrivileges = s.callerSlotPrivileges

/-- Host fields, stack pointer and all account memory outside the window `[lo, lo + n)`. -/
structure Around (lo : Ptr) (n : Nat) (s t : SvmState) : Prop extends HostEq s t where
  sp : t.stackSp = s.stackSp
  mem : ∀ x : Ptr, ¬ inSpanNat lo n x → t.mem x = s.mem x

theorem HostEq.refl (s : SvmState) : HostEq s s := ⟨rfl, rfl, rfl⟩
theorem HostEq.trans {a b c : SvmState} (h : HostEq a b) (k : HostEq b c) : HostEq a c :=
  ⟨k.handler.trans h.handler, k.slot.trans h.slot, k.privileges.trans h.privileges⟩
theorem Around.refl {lo n} (s : SvmState) : Around lo n s s := ⟨.refl s, rfl, fun _ _ => rfl⟩
theorem Around.trans {lo n} {a b c : SvmState} (h : Around lo n a b) (k : Around lo n b c) : Around lo n a c :=
  ⟨h.toHostEq.trans k.toHostEq, k.sp.trans h.sp, fun x o => (k.mem x o).trans (h.mem x o)⟩

/-- A relation that a sequence of steps can carry. -/
structure Carries (R : SvmState → SvmState → Prop) : Prop where
  refl : ∀ s, R s s
  trans : ∀ {a b c}, R a b → R b c → R a c

theorem hostEq_carries : Carries HostEq := ⟨.refl, .trans⟩
theorem around_carries {lo n} : Carries (Around lo n) := ⟨.refl, .trans⟩

variable {R C : SvmState → SvmState → Prop} {α β : Type}

theorem Keeps.same (c : Carries R) {m : SolanaM α} (h : StateEq m) : Keeps R m := fun s _ _ run => by
  unfold StateEq at h; exact h _ _ _ run ▸ c.refl s
theorem Keeps.pure (c : Carries R) (a : α) : Keeps R (Pure.pure a : SolanaM α) := .same c (.pure a)
theorem Keeps.fail (e : UInt64) : Keeps R (SolanaM.fail e : SolanaM α) := fun _ _ _ run => by cases run
theorem Keeps.bind (c : Carries R) {m : SolanaM α} {k : α → SolanaM β} (hm : Keeps R m) (hk : ∀ a, Keeps R (k a)) : Keeps R (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run; c.trans (hm _ _ _ h1) (hk a _ _ _ h2)
theorem Keeps.ite {p : Prop} [Decidable p] {t f : SolanaM α} (ht : Keeps R t) (hf : Keeps R f) : Keeps R (if p then t else f) := by
  split <;> assumption

theorem Reaches.before (c : Carries R) {m : SolanaM α} {k : α → SolanaM β} (hm : Keeps R m) (hk : ∀ a, Reaches R C (k a)) : Reaches R C (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run; let ⟨x, y, p, q, r⟩ := hk a _ _ _ h2; ⟨x, y, c.trans (hm _ _ _ h1) p, q, r⟩
theorem Reaches.after (c : Carries R) {m : SolanaM α} {k : α → SolanaM β} (hm : Reaches R C m) (hk : ∀ a, Keeps R (k a)) : Reaches R C (m >>= k) :=
  fun _ _ _ run => let ⟨a, _, h1, h2⟩ := step_bind run; let ⟨x, y, p, q, r⟩ := hm _ _ _ h1; ⟨x, y, p, q, c.trans r (hk a _ _ _ h2)⟩
theorem Reaches.ite {p : Prop} [Decidable p] {t f : SolanaM α} (ht : Reaches R C t) (hf : Reaches R C f) : Reaches R C (if p then t else f) := by
  split <;> assumption
theorem Reaches.call (c : Carries R) {m : SolanaM α} (h : ∀ s r t, m s = .ok r t → C s t) : Reaches R C m :=
  fun s r t run => ⟨s, t, c.refl s, h s r t run, c.refl t⟩

theorem Keeps.storeU64 {lo : Ptr} {n : Nat} (d o v : UInt64) (fit : lo.toNat ≤ (d + o).toNat ∧ (d + o).toNat + 8 ≤ lo.toNat + n)
    (cap : lo.toNat + n ≤ 2 ^ 64) : Keeps (Around lo n) (storeU64 d o v) := fun s r t run => by
  have w := WritesWithin.storeU64 d o v (by omega) s r t run
  cases run
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, fun x hx => w x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢; omega)⟩
theorem Keeps.storeU8 {lo : Ptr} {n : Nat} (d o : UInt64) (v : UInt8) (fit : lo.toNat ≤ (d + o).toNat ∧ (d + o).toNat + 1 ≤ lo.toNat + n) :
    Keeps (Around lo n) (storeU8 d o v) := fun s r t run => by
  have w := WritesWithin.storeU8 d o v s r t run
  cases run
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, fun x hx => w x (by simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢; omega)⟩

theorem StateEq_cursor (v : AccountView) : StateEq (AccountView.nextCursor v) := by
  unfold StateEq; exact fun s a u h => ((nextCursor_ok_iff v a s u).mp h).1
theorem StateEq_raw8 (p : Ptr) : StateEq (rawLoadU8 p) := by unfold StateEq; intro _ _ _ h; cases h; rfl
theorem StateEq_canWrite (v : AccountView) : StateEq (AccountView.isWritable v) := by unfold StateEq; intro _ _ _ h; cases h; rfl
theorem StateEq_mulDivCeil (a b d : UInt64) : StateEq (LeanSVM.Math.mulDiv64Ceil a b d) := by
  unfold StateEq; intro s r t h
  rw [DslArith.mulDiv64Ceil_eval] at h
  split at h <;> cases h
  rfl
theorem StateEq_skip (p : Ptr) (k : UInt64) : StateEq (Input.skipAccounts p k) := by
  induction n : k.toNat generalizing p k with
  | zero =>
    obtain rfl : k = 0 := UInt64.toNat_inj.mp n
    unfold Input.skipAccounts; simp only [↓reduceDIte]; exact .pure _
  | succ m ih =>
    have ne : k ≠ 0 := fun h => by subst h; simp at n
    unfold Input.skipAccounts; simp only [ne, ↓reduceDIte]
    have one : (1 : UInt64).toNat = 1 := rfl
    exact .bind (StateEq_cursor p) fun q => ih q (k - 1) (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; omega)

/-- The clock read changes the stack pointer and stack bytes only. -/
theorem Keeps.clock : Keeps HostEq OracleAdapter.getClockSlotAndTs := by
  unfold OracleAdapter.getClockSlotAndTs
  refine .bind hostEq_carries (fun _ _ _ h => by unfold stackAlloc rawStackAlloc at h; cases h; exact ⟨rfl, rfl, rfl⟩) fun _ =>
    .bind hostEq_carries (fun s r t h => ?_) fun _ => .bind hostEq_carries (.same hostEq_carries (.require _ _)) fun _ =>
    .bind hostEq_carries (.same hostEq_carries (.loadU64 _ _)) fun _ => .bind hostEq_carries (.same hostEq_carries (.loadU64 _ _)) fun _ => .pure hostEq_carries _
  unfold sysGetClock at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨rfl, rfl, rfl⟩
end Percolator.Core.Audit
