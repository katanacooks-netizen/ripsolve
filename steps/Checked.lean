import Percolator.Verify.Ripsolve.Step
import Percolator.GovernanceModule
/-! A program that parses by hand and looks for repeated accounts only along the way, some of them after a write. -/
namespace Percolator.Verify.Checked
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- `[book, owner, note]`, data `[1, kind]`. -/
def prog (input : Ptr) : SolanaM Unit := do
  let (n, book, ix, pid) ← Input.parseIxOnly input
  SolanaM.require (n >= 3 && ix.len >= 2) Err.invalidInstructionData
  let owner ← AccountView.nextCursor book
  let note ← AccountView.nextCursor owner
  GovernanceModule.checkSized book pid 16
  storeU64 (AccountView.dataPtr book) 8 1
  AccountView.requireNonDup owner Err.invalidArgument
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  if (← loadU8 ix.ptr 1) == 0 then
    AccountView.requireNonDup note Err.invalidArgument
  else
    AccountView.requireNonDup note Err.illegalOwner
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr note) pid) Err.illegalOwner

def Enabled (x : Query.Inputs (Fin 3)) (_ : Scope) (_ : Chain) : Prop :=
  2 ≤ x.ix.size ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = 16 ∧ x.signer 1 = true ∧
  (byteArrayRead x.ix 1 = 0 ∨ (x.acct 2).owner = x.pid)
def Effect (_ : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) := [put 0 8 1]

#read_handler op1 3 op 1 := prog
theorem mark : ExitStepIff ⟨prog, defaultCpiHandler⟩ 1 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op1 (by ripsolve)
end Percolator.Verify.Checked
