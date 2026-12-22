import Percolator.Verify.Ripsolve.Step
import Percolator.IncentivesModule
namespace Percolator.Verify.IncentivesOp8
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.IncentivesModule Percolator.Audit Ripsolve.Any Ripsolve.Any.Follow

/-! Op 8 on `[config, proposal, target]`: a veto removes the pending change that the proposal had made. What it had changed is the proposal's
`actionKind`: 0 a new target, 1 the weight of a target, 2 the mint rate. -/
def actionKind (proposal : ChainAcct) : UInt8 := byteArrayRead proposal.data 5

/-- The mint rate. `target` must be given but is not looked at: it may be any account. -/
def rate : Case 2 := { lenOk := (3 ≤ ·), minLen := 3, When := fun x => actionKind (x.acct 1) = 2 }
def newTarget : Case 3 := { lenOk := (3 ≤ ·), minLen := 3, When := fun x => actionKind (x.acct 1) = 0 }
/-- All other kinds; `WeightEnabled` accepts only 1. -/
def weight : Case 3 := { lenOk := (3 ≤ ·), minLen := 3, When := fun x => actionKind (x.acct 1) ≠ 2 ∧ actionKind (x.acct 1) ≠ 0 }
theorem covers : Covers [⟨2, rate⟩, ⟨3, newTarget⟩, ⟨3, weight⟩] := by cover_cases

/-- The proposal belongs to the realm of this config and has been vetoed. -/
def Vetoed (config proposal : ChainAcct) (pid : Pubkey) (writable : Bool) (slot : UInt64) : Prop :=
  config.owner = pid ∧ config.data.size = IncentiveConfig.size.toNat ∧ byteArrayReadU32 config.data 0 = INC_CFG_MAGIC ∧ writable = true ∧
  proposal.owner = byteArrayReadPubkey config.data 40 ∧ proposal.data.size = GovernanceModule.GovProposal.size.toNat ∧
  byteArrayReadU32 proposal.data 0 = GovernanceModule.GOV_PROP_MAGIC ∧ byteArrayReadPubkey proposal.data 8 = byteArrayReadPubkey config.data 72 ∧
  byteArrayRead proposal.data 4 = 2 ∧ 0 < byteArrayReadU64 config.data 128 ∧ byteArrayReadU64 config.data 136 ≤ slot
/-- The epoch of `slot`: slots since the genesis slot, by the length of an epoch. -/
def epoch (config : ChainAcct) (slot : UInt64) : UInt64 := (slot - byteArrayReadU64 config.data 136) / byteArrayReadU64 config.data 128
/-- The part of the weight reserve that the target holds. -/
def held (target : ChainAcct) : UInt64 :=
  targetWeightBound (byteArrayReadU64 target.data 104) (byteArrayReadU64 target.data 112) (byteArrayReadU64 target.data 120)
/-- The target of this config has a pending change by this proposal, not active yet. -/
def Pending (config proposal target : ChainAcct) (pid configKey : Pubkey) (writable : Bool) (slot : UInt64) : Prop :=
  target.owner = pid ∧ target.data.size = IncentiveTarget.size.toNat ∧ byteArrayReadU32 target.data 0 = INC_TARGET_MAGIC ∧ writable = true ∧
  byteArrayReadPubkey target.data 8 = configKey ∧ epoch config slot < byteArrayReadU64 target.data 120 ∧
  byteArrayReadU64 target.data 136 = byteArrayReadU64 proposal.data 40 ∧ held target ≤ byteArrayReadU64 config.data 200

def RateEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (c : Chain) : Prop :=
  Vetoed (x.acct 0) (x.acct 1) x.pid (x.writable 0) c.slot ∧ epoch (x.acct 0) c.slot < byteArrayReadU64 (x.acct 0).data 176 ∧
  byteArrayReadU64 (x.acct 0).data 192 = byteArrayReadU64 (x.acct 1).data 40
def RateEffect (_ : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) := [put 0 168 0, put 0 176 0, put 0 192 0]

def NewTargetEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop :=
  let seeds := u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes (x.key 0) ++ pubkeyToBytes (byteArrayReadPubkey (x.acct 1).data 48)
  Vetoed (x.acct 0) (x.acct 1) x.pid (x.writable 0) c.slot ∧ Pending (x.acct 0) (x.acct 1) (x.acct 2) x.pid (x.key 0) (x.writable 2) c.slot ∧
  (pda seeds x.pid).isSome = true ∧ pdaKey seeds x.pid = x.key 2 ∧
  byteArrayReadU64 (x.acct 2).data 104 = 0 ∧ 1 ≤ byteArrayReadU64 (x.acct 0).data 184
/-- The target is no longer one, and its weight is free again. -/
def NewTargetEffect (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) :=
  [put32 2 0 0, put 2 112 0, put 2 120 0, put 2 136 0, put 0 184 (byteArrayReadU64 (x.acct 0).data 184 - 1),
   put 0 200 (byteArrayReadU64 (x.acct 0).data 200 - held (x.acct 2))]

def WeightEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop :=
  actionKind (x.acct 1) = 1 ∧ Vetoed (x.acct 0) (x.acct 1) x.pid (x.writable 0) c.slot ∧
  Pending (x.acct 0) (x.acct 1) (x.acct 2) x.pid (x.key 0) (x.writable 2) c.slot ∧ x.key 2 = byteArrayReadPubkey (x.acct 1).data 48 ∧
  (byteArrayReadU64 (x.acct 0).data 200 - held (x.acct 2)).toNat + (byteArrayReadU64 (x.acct 2).data 104).toNat < 2 ^ 64
/-- The active weight stays reserved, the pending one is free again. -/
def WeightEffect (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) :=
  [put 2 112 0, put 2 120 0, put 2 136 0,
   put 0 200 (byteArrayReadU64 (x.acct 0).data 200 - held (x.acct 2) + byteArrayReadU64 (x.acct 2).data 104)]

#read_handler op8rate 2 op 8 case rate := IncentivesModule.dispatch
theorem vetoRate : CaseStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 8 (fun _ => .distinct) rate RateEnabled (Writes RateEffect) :=
  step_from op8rate (by ripsolve)

#read_handler op8new 3 op 8 case newTarget := IncentivesModule.dispatch
theorem vetoNewTarget : CaseStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 8 (fun _ => .distinct) newTarget NewTargetEnabled (Writes NewTargetEffect) :=
  step_from op8new (by ripsolve)

#read_handler op8weight 3 op 8 case weight := IncentivesModule.dispatch
theorem vetoWeight : CaseStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 8 (fun _ => .distinct) weight WeightEnabled (Writes WeightEffect) :=
  step_from op8weight (by ripsolve)
end Percolator.Verify.IncentivesOp8
