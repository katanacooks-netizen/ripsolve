import Percolator.Verify.Ripsolve.Step
import Percolator.IncentivesModule
namespace Percolator.Verify.IncentivesOp7
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.IncentivesModule Percolator.Audit Ripsolve.Any

/-- Op 7 on `[config, proposal, applied, dest]`: close the record that a proposal was applied, once the deadline for applying it is over. -/
def Enabled (x : Query.Inputs (Fin 4)) (_ : Scope) (c : Chain) : Prop :=
  let cfg := (x.acct 0).data
  let prop := (x.acct 1).data
  let applied := (x.acct 2).data
  let delay := (byteArrayReadU64 cfg 144).toNat + 2
  let deadline := (byteArrayReadU64 prop 120).toNat + delay * (byteArrayReadU64 cfg 128).toNat
  let seeds := u32ToLeBytes TAG_INC_APPLIED ++ pubkeyToBytes (x.key 0) ++ pubkeyToBytes (x.key 1)
  (x.acct 0).owner = x.pid ∧ cfg.size = IncentiveConfig.size.toNat ∧ byteArrayReadU32 cfg 0 = INC_CFG_MAGIC ∧
  (x.acct 1).owner = byteArrayReadPubkey cfg 40 ∧ prop.size = GovernanceModule.GovProposal.size.toNat ∧
  byteArrayReadU32 prop 0 = GovernanceModule.GOV_PROP_MAGIC ∧ byteArrayReadPubkey prop 8 = byteArrayReadPubkey cfg 72 ∧
  (x.acct 2).owner = x.pid ∧ applied.size = AppliedProposal.size.toNat ∧ byteArrayReadU32 applied 0 = INC_APPLIED_MAGIC ∧
  byteArrayReadPubkey applied 8 = x.key 0 ∧ byteArrayReadU64 applied 72 = byteArrayReadU64 prop 40 ∧
  (pda seeds x.pid).isSome = true ∧ pdaKey seeds x.pid = x.key 2 ∧ x.writable 2 = true ∧ x.writable 3 = true ∧
  delay < 2 ^ 64 ∧ deadline ≤ c.slot.toNat ∧ (x.acct 3).lamports.toNat + (x.acct 2).lamports.toNat < 2 ^ 64

def Effect (_ : Query.Inputs (Fin 4)) (_ : Chain) : List (Wr 4) := [put8 2 4 0, put32 2 0 DEAD_MAGIC]
/-- All lamports of the record go to `dest`, so the record's account is gone. -/
def Payments (x : Query.Inputs (Fin 4)) (_ : Chain) : List (Pay 4) := [⟨2, 3, (x.acct 2).lamports⟩]

#read_handler op7 4 op 7 := IncentivesModule.dispatch
theorem closeApplied : ExitStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 7 (fun _ => .distinct) (fun _ _ _ => True) Enabled none
    (WritesPays Effect Payments) :=
  step_from op7 (by ripsolve)
end Percolator.Verify.IncentivesOp7
