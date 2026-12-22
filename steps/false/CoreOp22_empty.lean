import Percolator.Verify.Ripsolve.Step
import Percolator.Core.Dispatch
namespace Percolator.Verify.CoreOp22
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any Ripsolve.Any.Follow

/-- Op 22 with exactly `[portfolio, owner]`: the owner removes the matcher. -/
def clear : Case 2 := { lenOk := (· = 2), minLen := 2 }
/-- Op 22 with `[portfolio, owner, matcher]` and perhaps more accounts: the owner sets the matcher. -/
def bind : Case 3 := { lenOk := (3 ≤ ·), minLen := 2 }
/-- The third case has no transaction, so its statement would say nothing. -/
def empty : Case 3 := { lenOk := (3 ≤ ·), minLen := 2, When := fun x => x.writable 0 = false ∧ x.writable 0 = true }
theorem covers : Covers [⟨2, clear⟩, ⟨3, bind⟩, ⟨3, empty⟩] := by cover_cases

/-- The signer owns the portfolio. -/
def Owner (portfolio : ChainAcct) (pid ownerKey : Pubkey) (writable signer : Bool) : Prop :=
  writable = true ∧ portfolio.owner = pid ∧ portfolio.data.size = 976 ∧ byteArrayReadU32 portfolio.data 0 = MAGIC_PORTFOLIO ∧
  signer = true ∧ byteArrayReadPubkey portfolio.data 56 = ownerKey
def ClearEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop := Owner (x.acct 0) x.pid (x.key 1) (x.writable 0) (x.signer 1)
def BindEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (_ : Chain) : Prop := Owner (x.acct 0) x.pid (x.key 1) (x.writable 0) (x.signer 1)
def ClearEffect (_ : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) := [put 0 112 0, put 0 120 0, put 0 128 0, put 0 136 0]
def ClearEffect3 (_ : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) := []
def BindEffect (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) := putWords 0 112 (x.key 2)

#read_handler op22clear 2 op 22 case clear := Percolator.Core.dispatch
theorem clearMatcher : CaseStepIff ⟨Percolator.Core.dispatch, defaultCpiHandler⟩ 22 (fun _ => .distinct) clear ClearEnabled (Writes ClearEffect) :=
  step_from op22clear (by ripsolve)

#read_handler op22bind 3 op 22 case bind := Percolator.Core.dispatch
theorem bindMatcher : CaseStepIff ⟨Percolator.Core.dispatch, defaultCpiHandler⟩ 22 (fun _ => .distinct) bind BindEnabled (Writes BindEffect) :=
  step_from op22bind (by ripsolve)

#read_handler op22empty 3 op 22 case empty := Percolator.Core.dispatch
theorem nothing : CaseStepIff ⟨Percolator.Core.dispatch, defaultCpiHandler⟩ 22 (fun _ => .distinct) empty BindEnabled (Writes ClearEffect3) :=
  step_from op22empty (by ripsolve)
end Percolator.Verify.CoreOp22
