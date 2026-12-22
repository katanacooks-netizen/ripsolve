import Percolator.Verify.Ripsolve.Step
import Percolator.GovernanceModule
/-! A small program for the rules on stack buffers: a program address, a word kept on the stack, flags read by hand. -/
namespace Percolator.Verify.Address
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- `[owner, record]`, data `[1, amount]`: the record at the address of `["ADDR", owner]` gets the amount. -/
def prog (input : Ptr) : SolanaM Unit := do
  let (owner, record, ix, pid) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len == 9) Err.invalidInstructionData
  SolanaM.require ((← rawLoadU8 ix.ptr) == 1) Err.invalidInstructionData
  SolanaM.require ((← rawLoadU8 (owner + ABI.accIsSignerOffset)) != 0) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable record) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr record) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen record) == 16) Err.invalidAccountData
  let args ← stackAlloc 16
  storeU64 args 8 (← loadU64 ix.ptr 1)
  let buf ← GovernanceModule.derivePda 0x52444441 (AccountView.keyPtr owner) (AccountView.keyPtr owner) 0 pid
  SolanaM.require (← pubkeyEq (buf + 72) (AccountView.keyPtr record)) Err.invalidArgument
  storeU64 (AccountView.dataPtr record) 8 (← loadU64 args 8)

def Enabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop :=
  x.ix.size = 9 ∧ x.signer 0 = true ∧ x.writable 1 = true ∧ (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = 16 ∧
  (pda (u32ToLeBytes 0x52444441 ++ pubkeyToBytes (x.key 0)) x.pid).isSome = true ∧ pdaKey (u32ToLeBytes 0x52444441 ++ pubkeyToBytes (x.key 0)) x.pid = x.key 1

def Effect (x : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) := [put 1 8 (byteArrayReadU64 x.ix 1)]

#read_handler op1 2 op 1 := prog
theorem deposit : ExitStepIff ⟨prog, defaultCpiHandler⟩ 1 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op1 (by ripsolve)
end Percolator.Verify.Address
