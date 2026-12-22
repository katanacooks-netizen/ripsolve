import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.SimpleOpsDsl
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.ResolvedClaims
open Percolator Percolator.Core.Impl Ripsolve.Flat

/-- A resolved market during its claims: the pool, the winnings not claimed yet, and totals since the start: claimed, paid, claims made. -/
structure Books where
  pool : UInt64
  left : UInt64
  claimed : Nat
  paid : Nat
  count : Nat

/-- One successful claim (Op 17), run by the program's own computation. -/
inductive Claim (num den : UInt64) : Books → Books → Prop
  | run {s : Books} {lb posPnl dRes dCap cap slot pool' dRes' cap' dCap' left' : UInt64}
      (ok : (claimCompute ((lb, posPnl, num, den), (s.pool, s.left, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', left')) :
      Claim num den s ⟨pool', left', s.claimed + posPnl.toNat, s.paid + (cap'.toNat - cap.toNat), s.count + 1⟩

/-- Resolving (Op 16) sets the rate `num / den` so that the pool covers all winnings at that rate. -/
theorem resolve_covers {w0 pool totPnl slot w0' num : UInt64} {ins buf rew tRes tIns tBuf tRew : UInt64}
    {hasIns hasRew hasBuf : Bool} {pool' ins' buf' rew' tRes' tIns' tBuf' tRew' : UInt64}
    (h : (resolveMarketHandler.compute (w0, pool, totPnl, (pool, ins, buf, rew), (tRes, tIns, tBuf, tRew), hasIns, hasRew, hasBuf) slot).eval =
      .ok (w0', num, (pool', ins', buf', rew'), (tRes', tIns', tBuf', tRew'))) (hpos : totPnl ≠ 0) :
    pool' = pool ∧ num.toNat = min pool.toNat totPnl.toNat ∧ totPnl.toNat * num.toNat ≤ pool'.toNat * totPnl.toNat := by ripsolve
theorem claim_cover {lb posPnl num den pool left dRes dCap cap slot pool' dRes' cap' dCap' left' : UInt64}
    (h : (claimCompute ((lb, posPnl, num, den), (pool, left, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', left'))
    (cover : left.toNat * num.toNat ≤ pool.toNat * den.toNat) : left'.toNat * num.toNat ≤ pool'.toNat * den.toNat := by ripsolve
theorem claim_totals {lb posPnl num den pool left dRes dCap cap slot pool' dRes' cap' dCap' left' : UInt64}
    (h : (claimCompute ((lb, posPnl, num, den), (pool, left, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', left')) :
    left'.toNat + posPnl.toNat = left.toNat ∧ pool'.toNat + (cap'.toNat - cap.toNat) = pool.toNat := by ripsolve
theorem claim_loss {lb posPnl num den pool left dRes dCap cap slot pool' dRes' cap' dCap' left' : UInt64} {claimed paid count : Nat}
    (h : (claimCompute ((lb, posPnl, num, den), (pool, left, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', left'))
    (hden : den ≠ 0) (loss : claimed * num.toNat + count ≤ paid * den.toNat + count * den.toNat) :
    (claimed + posPnl.toNat) * num.toNat + (count + 1) ≤ (paid + (cap'.toNat - cap.toNat)) * den.toNat + (count + 1) * den.toNat := by ripsolve
theorem loss_rate {claimed num den : Nat} (all : claimed ≤ den) : claimed * (den - num) ≤ den * (den - num) := by ripsolve
theorem loss_scaled {claimed paid count num den : Nat} (some : 0 < count) (rate : claimed * (den - num) ≤ den * (den - num))
    (loss : claimed * num + count ≤ paid * den + count * den) : claimed * den < (paid + count + (den - num)) * den := by ripsolve
theorem loss_bound {claimed paid count num den : Nat} (h : claimed * den < (paid + count + (den - num)) * den) :
    claimed - paid ≤ (den - num) + (count - 1) := by ripsolve
theorem affordable {posPnl num den pool left : UInt64} (cover : left.toNat * num.toNat ≤ pool.toNat * den.toNat)
    (hc : posPnl ≤ left) : posPnl.toNat * num.toNat / den.toNat ≤ pool.toNat := by ripsolve
theorem claim_full {lb posPnl den pool left dRes dCap cap slot pool' dRes' cap' dCap' left' : UInt64}
    (h : (claimCompute ((lb, posPnl, den, den), (pool, left, dRes, dCap, cap)) slot).eval = .ok (pool', dRes', cap', dCap', left'))
    (hden : den ≠ 0) : cap'.toNat - cap.toNat = posPnl.toNat := by ripsolve

/-- What holds between two claims. -/
def Fair (num den pool left : UInt64) (s : Books) : Prop :=
  s.left.toNat * num.toNat ≤ s.pool.toNat * den.toNat ∧ s.pool.toNat + s.paid = pool.toNat ∧ s.claimed + s.left.toNat = left.toNat ∧
  s.claimed * num.toNat + s.count ≤ s.paid * den.toNat + s.count * den.toNat ∧ (s.count = 0 → s.claimed = 0) ∧ (num = den → s.paid = s.claimed)
theorem fair_step {num den pool left : UInt64} (hden : den ≠ 0) (s t : Books) (f : Fair num den pool left s) (c : Claim num den s t) : Fair num den pool left t := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := f
  cases c with
  | run ok =>
    have ⟨l, p⟩ := claim_totals ok
    refine ⟨claim_cover ok f1, ?_, ?_, claim_loss ok hden f4, fun h => absurd h (Nat.succ_ne_zero _), ?_⟩
    · dsimp only; omega
    · dsimp only; omega
    · rintro rfl; have := claim_full ok hden; have := f6 rfl; dsimp only; omega

/-- All claims after a resolution (`den` is the winnings at that moment, `num ≤ den` the part that the pool covers), in any order and
number: together they are paid at most the pool, every atom is paid or still there, the next claim is always affordable, and all winners
together lose at most the shortfall `den - num` plus one atom of rounding for each claim after the first; nothing if nothing is short. -/
theorem resolved_claims_solvent {num den pool : UInt64} {y : Books} (hden : den ≠ 0)
    (cover : den.toNat * num.toNat ≤ pool.toNat * den.toNat) (run : Runs (Claim num den) ⟨pool, den, 0, 0, 0⟩ y) :
    y.paid ≤ pool.toNat ∧ y.pool.toNat + y.paid = pool.toNat ∧ y.claimed + y.left.toNat = den.toNat ∧
    (∀ c : UInt64, c ≤ y.left → c.toNat * num.toNat / den.toNat ≤ y.pool.toNat) ∧
    y.claimed - y.paid ≤ (den.toNat - num.toNat) + (y.count - 1) ∧ (num = den → y.paid = y.claimed) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := run.keep (Fair num den pool den) (fair_step hden) ⟨cover, rfl, Nat.zero_add _, by simp, fun _ => rfl, fun _ => rfl⟩
  refine ⟨f2 ▸ Nat.le_add_left .., f2, f3, fun c hc => affordable f1 hc, ?_, f6⟩
  rcases Nat.eq_zero_or_pos y.count with h | h
  · rw [f5 h]; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_sub _)) (Nat.zero_le _)
  · exact loss_bound (loss_scaled h (loss_rate (f3 ▸ Nat.le_add_right ..)) f4)
end Percolator.Verify.ResolvedClaims
