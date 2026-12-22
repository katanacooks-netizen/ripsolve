import Percolator.Verify.Ripsolve.Step
import Percolator.OracleAdapter
/-! The clock read into the program's own stack buffer, slot and time; two feed kinds of different sizes, so a later read is safe only because
the kind was compared before. -/
namespace Percolator.Verify.Clock
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- `[book, feed]`, data `[1, kind]`. -/
def prog (input : Ptr) : SolanaM Unit := do
  let (n, book, ix, pid) ← Input.parseIxOnly input
  SolanaM.require (n >= 2 && ix.len >= 2) Err.invalidInstructionData
  let feed ← AccountView.nextCursor book
  AccountView.requireNonDup book Err.invalidArgument
  AccountView.requireNonDup feed Err.invalidArgument
  SolanaM.require (← AccountView.isWritable book) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr book) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen book) == 24) Err.invalidAccountData
  let (slot, time) ← OracleAdapter.getClockSlotAndTs
  let kind ← loadU8 ix.ptr 1
  let price ← do
    let len ← AccountView.dataLen feed
    if kind == 0 then
      SolanaM.require (len >= 8) Err.accountDataTooSmall
    else
      if kind != 1 then SolanaM.fail Err.invalidArgument
      SolanaM.require (len >= 16) Err.accountDataTooSmall
    loadU64 (AccountView.dataPtr feed) 0
  if kind == 1 then
    SolanaM.require ((← loadU64 (AccountView.dataPtr feed) 8) <= time) Err.invalidArgument
  storeU64 (AccountView.dataPtr book) 0 slot
  storeU64 (AccountView.dataPtr book) 8 time
  storeU64 (AccountView.dataPtr book) 16 price

def Enabled (x : Query.Inputs (Fin 2)) (_ : Scope) (c : Chain) : Prop :=
  let kind := byteArrayRead x.ix 1
  let feed := (x.acct 1).data
  2 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = 24 ∧
  (kind = 0 ∧ 8 ≤ feed.size ∨ kind = 1 ∧ 16 ≤ feed.size ∧ byteArrayReadU64 feed 8 < c.unixTimestamp)
def Effect (x : Query.Inputs (Fin 2)) (c : Chain) : List (Wr 2) :=
  [put 0 0 c.slot, put 0 8 c.unixTimestamp, put 0 16 (byteArrayReadU64 (x.acct 1).data 0)]

#read_handler op1 2 op 1 := prog
theorem crank : ExitStepIff ⟨prog, defaultCpiHandler⟩ 1 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op1 (by ripsolve)
end Percolator.Verify.Clock
