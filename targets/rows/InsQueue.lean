import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsPoolRuns
open Percolator.InsuranceModule Ripsolve.Flat

/-- Insurance pool: cash, all shares, and shares waiting for withdrawal. -/
structure Queue where
  cash : Nat
  shares : Nat
  pending : Nat

/-- One operation by somebody else, while one user holds `b` shares and has `p` of them pending. Shares minted and cash paid are the
program's own formulas. -/
inductive OtherStep (b p : Nat) : Queue → Queue → Prop
  | deposit (s : Queue) (amt : Nat) : OtherStep b p s ⟨s.cash + amt, s.shares + insDepositMintNat s.shares s.cash amt, s.pending⟩
  | request (s : Queue) (r : Nat) (fit : s.pending + r ≤ s.shares) : OtherStep b p s ⟨s.cash, s.shares, s.pending + r⟩
  | cancel (s : Queue) (c : Nat) (fit : c + p ≤ s.pending) : OtherStep b p s ⟨s.cash, s.shares, s.pending - c⟩
  | withdraw (s : Queue) (w q : Nat) (burn : w + b ≤ s.shares) (pend : w + p ≤ s.pending) (pay : q ≤ insWithdrawPayoutNat w s.cash s.shares) :
      OtherStep b p s ⟨s.cash - q, s.shares - w, s.pending - w⟩

/-- The user's shares stay covered, and cash per share does not fall, compared with the start `o`. -/
def Kept (b p : Nat) (o s : Queue) : Prop :=
  b ≤ s.shares ∧ p ≤ s.pending ∧ s.pending ≤ s.shares ∧ o.cash * s.shares ≤ s.cash * o.shares

theorem deposit_step {b p amt : Nat} {s : Queue} (hb : 0 < b) (h : b ≤ s.shares ∧ p ≤ s.pending ∧ s.pending ≤ s.shares) :
    let m := insDepositMintNat s.shares s.cash amt
    (b ≤ s.shares + m ∧ p ≤ s.pending ∧ s.pending ≤ s.shares + m) ∧ s.cash * (s.shares + m) ≤ (s.cash + amt) * s.shares := by ripsolve
theorem withdraw_step {b p w q : Nat} {s : Queue} (h : b ≤ s.shares ∧ p ≤ s.pending ∧ s.pending ≤ s.shares)
    (burn : w + b ≤ s.shares) (pend : w + p ≤ s.pending) (pay : q ≤ insWithdrawPayoutNat w s.cash s.shares) :
    (b ≤ s.shares - w ∧ p ≤ s.pending - w ∧ s.pending - w ≤ s.shares - w) ∧ s.cash * (s.shares - w) ≤ (s.cash - q) * s.shares := by ripsolve
theorem payout_mono {b x y s t cap : Nat} (ht : 0 < t) (r : x * t ≤ y * s) :
    min (insWithdrawPayoutNat b x s) cap ≤ min (insWithdrawPayoutNat b y t) cap := by ripsolve

theorem kept_step {b p : Nat} {o s t : Queue} (hb : 0 < b) (h : Kept b p o s) (k : OtherStep b p s t) : Kept b p o t := by
  have hs : 0 < s.shares := Nat.lt_of_lt_of_le hb h.1
  have ⟨h1, h2, h3, h4⟩ := h
  cases k with
  | deposit amt => have ⟨⟨a, b, c⟩, d⟩ := deposit_step (amt := amt) hb ⟨h1, h2, h3⟩; exact ⟨a, b, c, ratio_trans hs h4 d⟩
  | request r fit => exact ⟨h1, Nat.le_add_right_of_le h2, fit, h4⟩
  | cancel c fit => exact ⟨h1, Nat.le_sub_of_add_le (Nat.add_comm c p ▸ fit), Nat.le_trans (Nat.sub_le ..) h3, h4⟩
  | withdraw w q burn pend pay => have ⟨⟨a, b, c⟩, d⟩ := withdraw_step ⟨h1, h2, h3⟩ burn pend pay; exact ⟨a, b, c, ratio_trans hs h4 d⟩
/-- Other users' deposits, withdrawal requests, cancels and withdrawals, in any order, never lower what a waiting withdrawal is paid (its
live value, capped at `cap`). Not covered: insurance fronted to a winner (Op 10, anyone can call it) and bad debt. Both can lower it. -/
theorem protected_payout_never_shrinks {b p cap : Nat} {x y : Queue} (hb : 0 < b) (run : Runs (OtherStep b p) x y)
    (hs : b ≤ x.shares) (hp : p ≤ x.pending) (hq : x.pending ≤ x.shares) :
    min (insWithdrawPayoutNat b x.cash x.shares) cap ≤ min (insWithdrawPayoutNat b y.cash y.shares) cap :=
  have k := run.keep (Kept b p x) (fun _ _ => kept_step hb) ⟨hs, hp, hq, Nat.le_refl _⟩
  payout_mono (Nat.lt_of_lt_of_le hb k.1) k.2.2.2
end Percolator.Verify.InsPoolRuns
