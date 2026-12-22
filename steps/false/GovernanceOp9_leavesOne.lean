import Percolator.Verify.Ripsolve.Step
import Percolator.GovernanceModule
namespace Percolator.Verify.GovernanceOp9
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.GovernanceModule Percolator.Audit Ripsolve.Any

/-- Op 9 on `[proposal, realm, dest]`: close a proposal that did not pass, or a text proposal, once its voting is over by one more period. -/
def Enabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop :=
  let prop := (x.acct 0).data
  let realm := (x.acct 1).data
  let over := (byteArrayReadU64 prop 120).toNat + (byteArrayReadU64 realm 40).toNat
  (x.acct 0).owner = x.pid ∧ prop.size = GovProposal.size.toNat ∧ byteArrayReadU32 prop 0 = GOV_PROP_MAGIC ∧
  (x.acct 1).owner = x.pid ∧ realm.size = GovRealm.size.toNat ∧ byteArrayReadU32 realm 0 = GOV_REALM_MAGIC ∧
  x.writable 0 = true ∧ x.writable 2 = true ∧ byteArrayReadPubkey prop 8 = x.key 1 ∧
  (byteArrayRead prop 4 = 0 ∨ byteArrayRead prop 5 = 3) ∧ over ≤ c.slot.toNat ∧
  (x.acct 2).lamports.toNat + (x.acct 0).lamports.toNat < 2 ^ 64

def Effect (_ : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) := [put32 0 0 DEAD_MAGIC]
/-- All lamports of the proposal go to `dest`, so the proposal's account is gone. -/
def Payments (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Pay 3) := [⟨0, 2, (x.acct 0).lamports - 1⟩]

#read_handler op9 3 op 9 := GovernanceModule.dispatch
theorem closeProposal : ExitStepIff ⟨GovernanceModule.dispatch, defaultCpiHandler⟩ 9 (fun _ => .distinct) (fun _ _ _ => True) Enabled none
    (WritesPays Effect Payments) :=
  step_from op9 (by ripsolve)
end Percolator.Verify.GovernanceOp9
