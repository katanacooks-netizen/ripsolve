import Percolator.Verify.Ripsolve.Step
import Percolator.LimitMatcher
namespace Percolator.Verify.LimitMatcherOp0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.LimitMatcher Percolator.Audit Ripsolve.Any

/-- Op 0 on `[book, owner, core, dex]`: a new order book, for one owner and one exchange of the program `core`. -/
def Enabled (x : Query.Inputs (Fin 4)) (_ : Scope) (_ : Chain) : Prop :=
  x.signer 0 = true ∧ x.signer 1 = true ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ (x.acct 0).data.size = BookOff.size.toNat ∧
  byteArrayReadU32 (x.acct 0).data 0 = 0 ∧ (x.acct 3).owner = x.key 2 ∧ (x.acct 3).data.size = DexOff.size.toNat ∧ byteArrayReadU32 (x.acct 3).data 0 = MAGIC_DEX

/-- Everything becomes zero, then the header is written. -/
def Effect (x : Query.Inputs (Fin 4)) (_ : Chain) : List (Wr 4) :=
  [zeros 0 0 896, put32 0 0 MAGIC_MRET, put32 0 4 0, putKey 0 144 (x.key 1), putKey 0 176 (x.key 2), putKey 0 208 (x.key 3)]

#read_handler op0 4 op 0 := LimitMatcher.dispatch
theorem initBook : ExitStepIff ⟨LimitMatcher.dispatch, defaultCpiHandler⟩ 0 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op0 (by ripsolve)
end Percolator.Verify.LimitMatcherOp0
