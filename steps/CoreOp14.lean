import Percolator.Verify.Ripsolve.Step
import Percolator.Core.Dispatch
namespace Percolator.Verify.CoreOp14
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- Op 14, start the wind-down of a market, on `[market]`: anyone may, once the oracle has been silent for longer than the market allows. -/
def Enabled (x : Query.Inputs (Fin 1)) (_ : Scope) (c : Chain) : Prop :=
  let market := (x.acct 0).data
  x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ market.size = Market.size.toNat ∧
  byteArrayReadU32 market 0 = MAGIC_MARKET ∧ byteArrayRead market Market.statusOff.toNat = STATUS_ACTIVE ∧
  (byteArrayReadU64 market Market.lastOracleSlotOff.toNat).toNat + (byteArrayReadU64 market Market.maxStalenessOff.toNat).toNat < c.slot.toNat

/-- Only the status byte changes; the program writes it as part of the first word. -/
def Effect (x : Query.Inputs (Fin 1)) (_ : Chain) : List (Wr 1) :=
  [put 0 0 ((byteArrayReadU64 (x.acct 0).data 0 &&& ~~~((0xFF : UInt64) <<< (Market.statusOff * 8))) ||| (STATUS_WINDDOWN.toUInt64 <<< (Market.statusOff * 8)))]

#read_handler op14 1 op 14 := Percolator.Core.dispatch
theorem startWindDown : ExitStepIff ⟨Percolator.Core.dispatch, defaultCpiHandler⟩ 14 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op14 (by ripsolve)
end Percolator.Verify.CoreOp14
