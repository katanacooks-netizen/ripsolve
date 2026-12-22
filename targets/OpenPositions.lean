import Percolator.Verify.Ripsolve
import Percolator.Core.Impl.AdminOpsDsl
namespace Percolator.Verify.OpenPositions
open Percolator Percolator.Core.Impl
/-- One open position: its raw size and the side index at which it was last settled. -/
structure Pos where
  raw : UInt64
  entry : UInt64
/-- What the positions of one side still owe (+) or are owed (-) at index `k`, in units of size times index. -/
def owes (k : UInt64) (ps : List Pos) : Int := (ps.map fun p => (p.raw.toNat : Int) * ((p.entry.toNat : Int) - k.toNat)).sum
def rawSum (ps : List Pos) : Nat := (ps.map fun p => p.raw.toNat).sum
/-- The pool and what losing positions still owe cover all realized gains, all fronted money and what winning positions are owed. -/
def Solvent (pool gains fronted kL kS : UInt64) (longs shorts : List Pos) : Prop :=
  ((gains.toNat : Int) + fronted.toNat) * (POS_SCALE.toNat * K_SCALE.toNat : Nat) ≤ (pool.toNat : Int) * (POS_SCALE.toNat * K_SCALE.toNat : Nat) + owes kL longs + owes kS shorts
/-- Moving the index by some amount moves what a side owes by its raw size times that amount, for any number of positions. -/
theorem owes_shift (k k' : UInt64) (ps : List Pos) : owes k' ps = owes k ps + (rawSum ps : Int) * ((k.toNat : Int) - k'.toNat) := by ripsolve
/-- An index update that does not raise what the market owes to all positions together keeps it solvent, for any number of positions. -/
theorem update_keeps_solvent {pool gains fronted kL kS kL' kS' rL rS : UInt64} {longs shorts : List Pos}
    (h : Solvent pool gains fronted kL kS longs shorts) (hL : rL.toNat = rawSum longs) (hS : rS.toNat = rawSum shorts)
    (pays : rL.toNat * kL'.toNat + rS.toNat * kS'.toNat ≤ rL.toNat * kL.toNat + rS.toNat * kS.toNat) :
    Solvent pool gains fronted kL' kS' longs shorts := by ripsolve
/-- Settling one losing long among any others: what it owes moves into the pool, rounded up, and its entry moves to the index. -/
theorem settle_loser_keeps_solvent {pool pool' gains fronted kL kS : UInt64} {before after shorts : List Pos} {p : Pos}
    (h : Solvent pool gains fronted kL kS (before ++ p :: after) shorts) (hk : kL.toNat ≤ p.entry.toNat)
    (paid : p.raw.toNat * (p.entry.toNat - kL.toNat) ≤ (pool'.toNat - pool.toNat) * (POS_SCALE.toNat * K_SCALE.toNat)) (hp : pool.toNat ≤ pool'.toNat) :
    Solvent pool' gains fronted kL kS (before ++ { p with entry := kL } :: after) shorts := by ripsolve
end Percolator.Verify.OpenPositions
