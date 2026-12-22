import Percolator.Verify.Ripsolve.Step
import Percolator.OracleAmmMatcher
namespace Percolator.Verify.OracleAmmExit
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

/-- The slot the exit unlocks: now plus the cooldown fixed in the AMM. -/
def unlock (x : Query.Inputs (Fin 3)) (c : Chain) : UInt64 := c.slot + byteArrayReadU64 (x.acct 0).data AmmOff.cooldownSlots.toNat
/-- Quoting slots not yet counted: those since the last reward update, none if the clock is not ahead of it. -/
def accrued (x : Query.Inputs (Fin 3)) (c : Chain) : UInt64 :=
  if c.slot > byteArrayReadU64 (x.acct 0).data AmmOff.lastRewardSlot.toNat then c.slot - byteArrayReadU64 (x.acct 0).data AmmOff.lastRewardSlot.toNat else 0

/-- Op 3, request an exit, on `[ctx, lpPfl, lpOwner]`: the owner is authorized, the AMM is not paused, no exit is pending,
and the unlock slot fits in 64 bits. -/
def RequestEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop :=
  let ctx := (x.acct 0).data
  Authorized x ∧ byteArrayRead ctx AmmOff.paused.toNat = 0 ∧ byteArrayReadU64 ctx AmmOff.exitRequestSlot.toNat = 0 ∧
  c.slot.toNat + (byteArrayReadU64 ctx AmmOff.cooldownSlots.toNat).toNat < 2 ^ 64

/-- The quoting slots are counted up to now, and the exit is requested now with its unlock slot. -/
def RequestEffect (x : Query.Inputs (Fin 3)) (c : Chain) : List (Wr 3) :=
  [put 0 AmmOff.cumActiveSlots (ammSatAdd64 (byteArrayReadU64 (x.acct 0).data AmmOff.cumActiveSlots.toNat) (accrued x c)),
   put 0 AmmOff.exitRequestSlot c.slot, put 0 AmmOff.exitUnlockSlot (unlock x c), put 0 AmmOff.lastRewardSlot c.slot]

#read_handler op3 3 op 3 := OracleAmmMatcher.dispatch
/-- Op 3 succeeds exactly when `RequestEnabled` holds, and then the only change to any account is `RequestEffect`. -/
theorem requestAmmExit : ExitStepIff ⟨OracleAmmMatcher.dispatch, defaultCpiHandler⟩ 3 (fun _ => .distinct) (fun _ _ _ => True) RequestEnabled none (Writes RequestEffect) :=
  step_from op3 (by ripsolve)
/-- Op 4, cancel a pending exit, on `[ctx, lpPfl, lpOwner]`: the owner is authorized and an exit is pending. -/
def CancelEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (_ : Chain) : Prop :=
  Authorized x ∧ byteArrayReadU64 (x.acct 0).data AmmOff.exitRequestSlot.toNat ≠ 0

/-- No exit stays pending, and the quoting period restarts now. -/
def CancelEffect (_ : Query.Inputs (Fin 3)) (c : Chain) : List (Wr 3) :=
  [put 0 AmmOff.exitRequestSlot 0, put 0 AmmOff.exitUnlockSlot 1, put 0 AmmOff.startSlot c.slot, put 0 AmmOff.lastRewardSlot c.slot]

#read_handler op4 3 op 4 := OracleAmmMatcher.dispatch
/-- Op 4 succeeds exactly when `CancelEnabled` holds, and then the only change to any account is `CancelEffect`. -/
theorem cancelAmmExit : ExitStepIff ⟨OracleAmmMatcher.dispatch, defaultCpiHandler⟩ 4 (fun _ => .distinct) (fun _ _ _ => True) CancelEnabled none (Writes CancelEffect) :=
  step_from op4 (by ripsolve)
end Percolator.Verify.OracleAmmExit
