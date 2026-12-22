import Percolator.Verify.Ripsolve.Step
import Percolator.Core.Dispatch
namespace Percolator.Verify.CoreOp5
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- Op 5 on `[dex, portfolio, owner]`: a new, empty portfolio for the signer. -/
def Enabled (x : Query.Inputs (Fin 3)) (_ : Scope) (_ : Chain) : Prop :=
  (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = 136 ∧ byteArrayReadU32 (x.acct 0).data 0 = MAGIC_DEX ∧
  x.writable 1 = true ∧ (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = 976 ∧ byteArrayReadU32 (x.acct 1).data 0 = 0 ∧ x.signer 2 = true

/-- Everything becomes zero, then the magic number, the exchange and the owner are written. -/
def Effect (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) :=
  [zeros 1 0 976, put 1 0 MAGIC_PORTFOLIO.toUInt64] ++ putWords 1 24 (x.key 0) ++ putWords 1 56 (x.key 2)

#read_handler op5 3 op 5 := Percolator.Core.dispatch
theorem initPortfolio : ExitStepIff ⟨Percolator.Core.dispatch, defaultCpiHandler⟩ 5 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op5 (by ripsolve)
end Percolator.Verify.CoreOp5
