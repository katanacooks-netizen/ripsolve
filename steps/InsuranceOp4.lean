import Percolator.Verify.Ripsolve.Step
import Percolator.InsuranceModule
namespace Percolator.Verify.InsuranceOp4
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.InsuranceModule Percolator.Audit Ripsolve.Any
open InsPoolOff (totalShares withdrawDelaySlots poolKind)

def asked (x : Query.Inputs (Fin 4)) : UInt64 := byteArrayReadU64 x.ix 1
/-- What backs the pool: the market's insurance with what it has fronted (kind 0), or its buffer; nothing if the market account
is not the live market that the pool was opened for. -/
def backing (x : Query.Inputs (Fin 4)) : UInt64 :=
  let pool := (x.acct 0).data
  let market := (x.acct 3).data
  if (x.acct 3).owner = byteArrayReadPubkey pool InsPoolOff.percolatorProg.toNat ∧ MktOff.size.toNat ≤ market.size then
    if byteArrayReadU32 market 0 = MAGIC_MARKET ∧ byteArrayReadU64 market MktOff.marketId.toNat = byteArrayReadU64 pool InsPoolOff.marketId.toNat then
      if byteArrayRead pool poolKind.toNat = 0 then InsuranceModule.satAdd64 (byteArrayReadU64 market MktOff.insurance.toNat) (byteArrayReadU64 market MktOff.insFronted.toNat)
      else byteArrayReadU64 market MktOff.buffer.toNat
    else 0
  else 0
/-- The asked shares' part of the backing, rounded down. -/
def payout (x : Query.Inputs (Fin 4)) : Nat := (asked x).toNat * (backing x).toNat / (byteArrayReadU64 (x.acct 0).data totalShares.toNat).toNat

/-- Op 4, queue a withdrawal, on `[pool, receipt, owner, market]`. -/
def Enabled (x : Query.Inputs (Fin 4)) (_ : Scope) (c : Chain) : Prop :=
  let pool := (x.acct 0).data
  let receipt := (x.acct 1).data
  9 ≤ x.ix.size ∧ x.writable 1 = true ∧ x.signer 2 = true ∧
  (x.acct 0).owner = x.pid ∧ InsPoolOff.size.toNat ≤ pool.size ∧ byteArrayReadU32 pool 0 = MAGIC_INS_POOL ∧
  (x.acct 1).owner = x.pid ∧ receipt.size = InsRecOff.size.toNat ∧ byteArrayReadU32 receipt 0 = MAGIC_INS_RECPT ∧
  byteArrayReadPubkey receipt InsRecOff.pool.toNat = x.key 0 ∧ byteArrayReadPubkey receipt InsRecOff.owner.toNat = x.key 2 ∧
  byteArrayReadPubkey pool InsPoolOff.market.toNat = x.key 3 ∧
  0 < asked x ∧ asked x ≤ byteArrayReadU64 receipt InsRecOff.shares.toNat ∧ byteArrayReadU64 receipt InsRecOff.pendingWithdrawShares.toNat = 0 ∧
  0 < byteArrayReadU64 pool withdrawDelaySlots.toNat ∧ 0 < byteArrayReadU64 pool totalShares.toNat ∧
  payout x < 2 ^ 64 ∧ c.slot.toNat + (byteArrayReadU64 pool withdrawDelaySlots.toNat).toNat < 2 ^ 64

/-- The queued shares, when they were queued, when they unlock, and the most they can be paid. -/
def Effect (x : Query.Inputs (Fin 4)) (c : Chain) : List (Wr 4) :=
  [put 1 InsRecOff.pendingWithdrawShares (asked x), put 1 InsRecOff.withdrawRequestSlot c.slot,
   put 1 InsRecOff.withdrawUnlockSlot (c.slot + byteArrayReadU64 (x.acct 0).data withdrawDelaySlots.toNat),
   put 1 InsRecOff.exitCapPayout (UInt64.ofNat (payout x))]

#read_handler op4 4 op 4 := InsuranceModule.dispatch
theorem request : ExitStepIff ⟨InsuranceModule.dispatch, defaultCpiHandler⟩ 4 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op4 (by ripsolve)
end Percolator.Verify.InsuranceOp4
