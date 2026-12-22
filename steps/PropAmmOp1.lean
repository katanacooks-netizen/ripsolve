import Percolator.Verify.Ripsolve.Step
import Percolator.Matcher
namespace Percolator.Verify.PropAmmOp1
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Matcher Percolator.Audit Ripsolve.Any

/-- Op 1 on `[quote, owner]`, data `[1, flag : u8, _, _, spread : u64, size : u64, limit : u64]`: the owner sets the quote. -/
def Enabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop :=
  let quote := (x.acct 0).data
  28 ≤ x.ix.size ∧ x.signer 1 = true ∧ x.writable 0 = true ∧ (x.acct 0).owner = x.pid ∧ quote.size = PropOff.size.toNat ∧
  byteArrayReadU32 quote 0 = MAGIC_MRET ∧ byteArrayReadPubkey quote 144 = x.key 1 ∧
  byteArrayReadU64 x.ix 4 ≤ BPS_DEN ∧ 0 < byteArrayReadU64 x.ix 20

def Effect (x : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) :=
  [put8 0 200 (byteArrayRead x.ix 1), put 0 176 (byteArrayReadU64 x.ix 4), put 0 184 (byteArrayReadU64 x.ix 12), put 0 192 (byteArrayReadU64 x.ix 20)]

#read_handler op1 2 op 1 := Matcher.dispatch
theorem setQuote : ExitStepIff ⟨Matcher.dispatch, defaultCpiHandler⟩ 1 (fun _ => .distinct) (fun _ _ _ => True) Enabled none (Writes Effect) :=
  step_from op1 (by ripsolve)
end Percolator.Verify.PropAmmOp1
