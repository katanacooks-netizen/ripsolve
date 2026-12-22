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
/-- False without `pays`: winners are owed more than losers owe. -/
theorem update_keeps_solvent {pool gains fronted kL kS kL' kS' rL rS : UInt64} {longs shorts : List Pos}
    (h : Solvent pool gains fronted kL kS longs shorts) (hL : rL.toNat = rawSum longs) (hS : rS.toNat = rawSum shorts) :
    Solvent pool gains fronted kL' kS' longs shorts := by ripsolve
end Percolator.Verify.OpenPositions
