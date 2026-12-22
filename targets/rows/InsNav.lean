import Percolator.Verify.Ripsolve
import Percolator.InsuranceModule
namespace Percolator.Verify.InsPoolNav
open Percolator.InsuranceModule Ripsolve.Flat

/-- Insurance pool before its market is resolved: cash, amount fronted to the market, all shares. -/
structure Pool where
  cash : Nat
  fronted : Nat
  shares : Nat

/-- One operation. Shares minted and cash paid are the program's own formulas. -/
inductive Step : Pool → Pool → Prop
  | deposit (s : Pool) (amt : Nat) : Step s ⟨s.cash + amt, s.fronted, s.shares + insDepositMintNat s.shares (s.cash + s.fronted) amt⟩
  | donate (s : Pool) (amt : Nat) : Step s ⟨s.cash + amt, s.fronted, s.shares⟩
  | withdraw (s : Pool) (w q : Nat) (burn : w < s.shares) (pay : q ≤ insWithdrawPayoutNat w s.cash s.shares) : Step s ⟨s.cash - q, s.fronted, s.shares - w⟩
  | front (s : Pool) (x : Nat) (fit : x ≤ s.cash) : Step s ⟨s.cash - x, s.fronted + x, s.shares⟩
  | repay (s : Pool) (x : Nat) (fit : x ≤ s.fronted) : Step s ⟨s.cash + x, s.fronted - x, s.shares⟩

theorem deposit_step {s : Pool} {amt : Nat} (h : 0 < s.shares) :
    (s.cash + s.fronted) * (s.shares + insDepositMintNat s.shares (s.cash + s.fronted) amt) ≤ (s.cash + amt + s.fronted) * s.shares := by ripsolve
theorem withdraw_step {s : Pool} {w q : Nat} (burn : w < s.shares) (pay : q ≤ insWithdrawPayoutNat w s.cash s.shares) :
    (s.cash + s.fronted) * (s.shares - w) ≤ (s.cash - q + s.fronted) * s.shares := by ripsolve
theorem moves_step {s : Pool} {x : Nat} : (s.cash + s.fronted) * s.shares ≤ (s.cash + x + s.fronted) * s.shares ∧
    (x ≤ s.cash → (s.cash + s.fronted) * s.shares ≤ (s.cash - x + (s.fronted + x)) * s.shares) ∧
    (x ≤ s.fronted → (s.cash + s.fronted) * s.shares ≤ (s.cash + x + (s.fronted - x)) * s.shares) := by ripsolve

/-- Until the market is resolved, no sequence of operations lowers the pool's value (cash plus fronted) per share. -/
theorem insPoolTrace_nav_nondecreasing {x y : Pool} (positive : 0 < x.shares) (run : Runs Step x y) :
    0 < y.shares ∧ (x.cash + x.fronted) * y.shares ≤ (y.cash + y.fronted) * x.shares :=
  run.keep (fun s => 0 < s.shares ∧ (x.cash + x.fronted) * s.shares ≤ (s.cash + s.fronted) * x.shares) (fun s t h k => by
    cases k with
    | deposit amt => exact ⟨Nat.add_pos_left h.1 _, ratio_trans h.1 h.2 (deposit_step h.1)⟩
    | donate amt => exact ⟨h.1, ratio_trans h.1 h.2 moves_step.1⟩
    | withdraw w q burn pay => exact ⟨Nat.sub_pos_of_lt burn, ratio_trans h.1 h.2 (withdraw_step burn pay)⟩
    | front x fit => exact ⟨h.1, ratio_trans h.1 h.2 (moves_step.2.1 fit)⟩
    | repay x fit => exact ⟨h.1, ratio_trans h.1 h.2 (moves_step.2.2 fit)⟩) ⟨positive, Nat.le_refl _⟩
end Percolator.Verify.InsPoolNav
