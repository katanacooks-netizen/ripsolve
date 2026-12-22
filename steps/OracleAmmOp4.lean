import Percolator.Verify.Ripsolve.Step
import Percolator.OracleAmmMatcher
namespace Percolator.Verify.OracleAmmOp4
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.OracleAmmMatcher Percolator.Audit Ripsolve.Any

/-- `ctx` (writable) is this program's AMM account, `lpPfl` is the Portfolio that the AMM pins and it is owned by the
pinned Percolator program, and `lpOwner` signs as that Portfolio's owner. -/
@[reducible] def Authorized (x : Query.Inputs (Fin 3)) : Prop :=
  let ctx := (x.acct 0).data
  let lpPfl := (x.acct 1).data
  x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ ctx.size = AmmOff.size.toNat ∧ byteArrayReadU32 ctx AmmOff.magic.toNat = MAGIC_MRET ∧
  byteArrayReadPubkey ctx AmmOff.lpPfl.toNat = x.key 1 ∧ (x.acct 1).owner = byteArrayReadPubkey ctx AmmOff.percolatorProg.toNat ∧
  lpPfl.size = PflOff.size.toNat ∧ byteArrayReadU32 lpPfl PflOff.magic.toNat = MAGIC_PORTFOLIO ∧
  x.signer 2 = true ∧ byteArrayReadPubkey lpPfl PflOff.owner.toNat = x.key 2

/-- Op 4, cancel a pending exit, on `[ctx, lpPfl, lpOwner]`: the owner is authorized and an exit is pending. -/
def Enabled (x : Query.Inputs (Fin 3)) (_ : Scope) (_ : Chain) : Prop :=
  Authorized x ∧ byteArrayReadU64 (x.acct 0).data AmmOff.exitRequestSlot.toNat ≠ 0

/-- No exit stays pending, and the quoting period restarts now. -/
def Effect (_ : Query.Inputs (Fin 3)) (c : Chain) : List (Wr 3) :=
  [put 0 AmmOff.exitRequestSlot 0, put 0 AmmOff.exitUnlockSlot 0, put 0 AmmOff.startSlot c.slot, put 0 AmmOff.lastRewardSlot c.slot]

#read_handler op4 3 op 4 := OracleAmmMatcher.dispatch
/-- Op 4 succeeds exactly when `Enabled` holds, and then the only change to any account is `Effect`. -/
theorem cancelAmmExit : ExitStepIff ⟨OracleAmmMatcher.dispatch, defaultCpiHandler⟩ 4 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op4 (by ripsolve)
end Percolator.Verify.OracleAmmOp4
