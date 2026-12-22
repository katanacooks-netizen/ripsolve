import Percolator.Verify.Ripsolve.Step
import Percolator.InsuranceModule
namespace Percolator.Verify.InsuranceOp5
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.InsuranceModule Percolator.Audit Ripsolve.Any

/-- Op 5, cancel a queued withdrawal, on `[receipt, owner]`: the owner named in the receipt signs. -/
def Enabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop :=
  let receipt := (x.acct 0).data
  x.writable 0 = true ∧ x.signer 1 = true ∧ (x.acct 0).owner = x.pid ∧ receipt.size = InsRecOff.size.toNat ∧
  byteArrayReadU32 receipt 0 = MAGIC_INS_RECPT ∧ byteArrayReadPubkey receipt InsRecOff.owner.toNat = x.key 1

/-- Nothing stays queued, and the risk period starts again. -/
def Effect (_ : Query.Inputs (Fin 2)) (c : Chain) : List (Wr 2) :=
  [put 0 InsRecOff.pendingWithdrawShares 0, put 0 InsRecOff.withdrawRequestSlot 0, put 0 InsRecOff.withdrawUnlockSlot 0,
   put 0 InsRecOff.exitCapPayout 0, put 0 InsRecOff.startSlot c.slot]

#read_handler op5 2 op 5 := InsuranceModule.dispatch
theorem cancel : ExitStepIff ⟨InsuranceModule.dispatch, defaultCpiHandler⟩ 5 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op5 (by ripsolve)
end Percolator.Verify.InsuranceOp5
