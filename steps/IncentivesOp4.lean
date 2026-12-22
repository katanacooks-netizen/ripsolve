import Percolator.Verify.Ripsolve.Step
import Percolator.IncentivesModule
namespace Percolator.Verify.IncentivesOp4
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.IncentivesModule Percolator.Audit Ripsolve.Any Ripsolve.Any.Follow

/-! Op 4 on `[config, proposal, applied, target]`: a passed proposal takes effect, once. What it changes is its `actionKind`:
0 a new target, 1 the weight of a target, 2 the mint rate. -/
def actionKind (proposal : ChainAcct) : UInt8 := byteArrayRead proposal.data 5
def newValue (proposal : ChainAcct) : UInt64 := byteArrayReadU64 proposal.data 112
def proposalId (proposal : ChainAcct) : UInt64 := byteArrayReadU64 proposal.data 40

/-- The mint rate. `target` must be given but is not looked at: it may be any account. -/
def rate : Case 3 := { lenOk := (4 ≤ ·), minLen := 4, When := fun x => actionKind (x.acct 1) = 2 }
def newTarget : Case 4 := { lenOk := (4 ≤ ·), minLen := 4, When := fun x => actionKind (x.acct 1) = 0 }
/-- All other kinds; `WeightEnabled` accepts only 1. -/
def weight : Case 4 := { lenOk := (4 ≤ ·), minLen := 4, When := fun x => actionKind (x.acct 1) ≠ 2 ∧ actionKind (x.acct 1) ≠ 0 }
theorem covers : Covers [⟨3, rate⟩, ⟨4, newTarget⟩, ⟨4, weight⟩] := by cover_cases

/-- The epoch of `slot`: slots since the genesis slot, by the length of an epoch; and the one in which the change becomes active. -/
def epoch (config : ChainAcct) (slot : UInt64) : UInt64 := (slot - byteArrayReadU64 config.data 136) / byteArrayReadU64 config.data 128
def activation (config : ChainAcct) (slot : UInt64) : UInt64 := epoch config slot + byteArrayReadU64 config.data 144
/-- A value that has just become active can be replaced only when the receipts of the epoch before are in. -/
def replaceable (config : ChainAcct) (activeFrom slot : UInt64) : Prop :=
  promotable activeFrom (epoch config slot) (decide (submitGraceSlots (byteArrayReadU64 config.data 128) ≤ (slot - byteArrayReadU64 config.data 136) % byteArrayReadU64 config.data 128)) = true

/-- The proposal belongs to the realm of this config, has passed, was not applied before and is still in time. -/
def Passed (config proposal applied : ChainAcct) (pid configKey proposalKey appliedKey : Pubkey) (configWritable appliedWritable : Bool) (slot : UInt64) : Prop :=
  let seeds := u32ToLeBytes TAG_INC_APPLIED ++ pubkeyToBytes configKey ++ pubkeyToBytes proposalKey
  let delay := (byteArrayReadU64 config.data 144).toNat
  let deadline := (byteArrayReadU64 proposal.data 120).toNat + (delay + 2) * (byteArrayReadU64 config.data 128).toNat
  config.owner = pid ∧ config.data.size = IncentiveConfig.size.toNat ∧ byteArrayReadU32 config.data 0 = INC_CFG_MAGIC ∧ configWritable = true ∧
  appliedWritable = true ∧ applied.owner = pid ∧ applied.data.size = AppliedProposal.size.toNat ∧ byteArrayRead applied.data 4 = 0 ∧
  proposal.owner = byteArrayReadPubkey config.data 40 ∧ proposal.data.size = GovernanceModule.GovProposal.size.toNat ∧
  byteArrayReadU32 proposal.data 0 = GovernanceModule.GOV_PROP_MAGIC ∧ byteArrayReadPubkey proposal.data 8 = byteArrayReadPubkey config.data 72 ∧
  byteArrayRead proposal.data 4 = 1 ∧ (pda seeds pid).isSome = true ∧ pdaKey seeds pid = appliedKey ∧
  0 < byteArrayReadU64 config.data 128 ∧ byteArrayReadU64 config.data 136 ≤ slot ∧ 1 ≤ delay ∧ newValue proposal ≤ BPS_DEN ∧
  delay + 2 < 2 ^ 64 ∧ deadline < 2 ^ 64 ∧ slot.toNat < deadline ∧ (epoch config slot).toNat + delay < 2 ^ 64
/-- `applied` now says that this proposal was applied. -/
def record {n : Nat} (applied : Fin n) (configKey proposalKey : Pubkey) (id : UInt64) : List (Wr n) :=
  [put32 applied 0 INC_APPLIED_MAGIC, put8 applied 4 1, putKey applied 8 configKey, putKey applied 40 proposalKey, put applied 72 id]

def RateEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop :=
  Passed (x.acct 0) (x.acct 1) (x.acct 2) x.pid (x.key 0) (x.key 1) (x.key 2) (x.writable 0) (x.writable 2) c.slot ∧
  replaceable (x.acct 0) (byteArrayReadU64 (x.acct 0).data 176) c.slot
def RateEffect (x : Query.Inputs (Fin 3)) (c : Chain) : List (Wr 3) :=
  record 2 (x.key 0) (x.key 1) (proposalId (x.acct 1)) ++
  [put 0 160 (effValue (byteArrayReadU64 (x.acct 0).data 160) (byteArrayReadU64 (x.acct 0).data 168) (byteArrayReadU64 (x.acct 0).data 176) (epoch (x.acct 0) c.slot)),
   put 0 168 (newValue (x.acct 1)), put 0 176 (activation (x.acct 0) c.slot), put 0 192 (proposalId (x.acct 1))]

def NewTargetEnabled (x : Query.Inputs (Fin 4)) (_ : Scope) (c : Chain) : Prop :=
  let config := (x.acct 0).data
  let seeds := u32ToLeBytes TAG_INC_TARGET ++ pubkeyToBytes (x.key 0) ++ pubkeyToBytes (byteArrayReadPubkey (x.acct 1).data 48)
  Passed (x.acct 0) (x.acct 1) (x.acct 2) x.pid (x.key 0) (x.key 1) (x.key 2) (x.writable 0) (x.writable 2) c.slot ∧
  (pda seeds x.pid).isSome = true ∧ pdaKey seeds x.pid = x.key 3 ∧ x.writable 3 = true ∧ (x.acct 3).owner = x.pid ∧
  (x.acct 3).data.size = IncentiveTarget.size.toNat ∧ byteArrayReadU32 (x.acct 3).data 0 = 0 ∧ byteArrayRead (x.acct 1).data 6 ≤ 4 ∧
  byteArrayReadU64 config 184 < byteArrayReadU64 config 152 ∧ byteArrayReadU64 config 152 ≤ MAX_TARGETS ∧
  (byteArrayReadU64 config 200).toNat + (newValue (x.acct 1)).toNat ≤ BPS_DEN.toNat
/-- The new target has weight 0 until the change becomes active; its weight is reserved now. -/
def NewTargetEffect (x : Query.Inputs (Fin 4)) (c : Chain) : List (Wr 4) :=
  record 2 (x.key 0) (x.key 1) (proposalId (x.acct 1)) ++
  [put32 3 0 INC_TARGET_MAGIC, put8 3 4 (byteArrayRead (x.acct 1).data 6), putKey 3 8 (x.key 0), putKey 3 40 (byteArrayReadPubkey (x.acct 1).data 48),
   putKey 3 72 (byteArrayReadPubkey (x.acct 1).data 80), put 3 104 0, put 3 112 (newValue (x.acct 1)), put 3 120 (activation (x.acct 0) c.slot),
   put 3 128 (byteArrayReadU64 (x.acct 0).data 184), put 3 136 (proposalId (x.acct 1)),
   put 0 184 (byteArrayReadU64 (x.acct 0).data 184 + 1), put 0 200 (byteArrayReadU64 (x.acct 0).data 200 + newValue (x.acct 1))]

/-- What the target holds of the weight reserve before, its weight now, and what it holds after. -/
def held (target : ChainAcct) : UInt64 :=
  targetWeightBound (byteArrayReadU64 target.data 104) (byteArrayReadU64 target.data 112) (byteArrayReadU64 target.data 120)
def weightNow (config target : ChainAcct) (slot : UInt64) : UInt64 :=
  effValue (byteArrayReadU64 target.data 104) (byteArrayReadU64 target.data 112) (byteArrayReadU64 target.data 120) (epoch config slot)
def holds (config proposal target : ChainAcct) (slot : UInt64) : UInt64 :=
  if weightNow config target slot < newValue proposal then newValue proposal else weightNow config target slot
def WeightEnabled (x : Query.Inputs (Fin 4)) (_ : Scope) (c : Chain) : Prop :=
  let reserve := byteArrayReadU64 (x.acct 0).data 200
  actionKind (x.acct 1) = 1 ∧ Passed (x.acct 0) (x.acct 1) (x.acct 2) x.pid (x.key 0) (x.key 1) (x.key 2) (x.writable 0) (x.writable 2) c.slot ∧
  (x.acct 3).owner = x.pid ∧ (x.acct 3).data.size = IncentiveTarget.size.toNat ∧ byteArrayReadU32 (x.acct 3).data 0 = INC_TARGET_MAGIC ∧
  x.writable 3 = true ∧ byteArrayReadPubkey (x.acct 3).data 8 = x.key 0 ∧ x.key 3 = byteArrayReadPubkey (x.acct 1).data 48 ∧
  replaceable (x.acct 0) (byteArrayReadU64 (x.acct 3).data 120) c.slot ∧ held (x.acct 3) ≤ reserve ∧
  (reserve - held (x.acct 3)).toNat + (holds (x.acct 0) (x.acct 1) (x.acct 3) c.slot).toNat ≤ BPS_DEN.toNat
def WeightEffect (x : Query.Inputs (Fin 4)) (c : Chain) : List (Wr 4) :=
  record 2 (x.key 0) (x.key 1) (proposalId (x.acct 1)) ++
  [put 3 104 (weightNow (x.acct 0) (x.acct 3) c.slot), put 3 112 (newValue (x.acct 1)), put 3 120 (activation (x.acct 0) c.slot),
   put 3 136 (proposalId (x.acct 1)),
   put 0 200 (byteArrayReadU64 (x.acct 0).data 200 - held (x.acct 3) + holds (x.acct 0) (x.acct 1) (x.acct 3) c.slot)]

#read_handler op4rate 3 op 4 case rate := IncentivesModule.dispatch
theorem applyRate : CaseStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 4 (fun _ => .distinct) rate RateEnabled (Writes RateEffect) :=
  step_from op4rate (by ripsolve)

#read_handler op4new 4 op 4 case newTarget := IncentivesModule.dispatch
theorem applyNewTarget : CaseStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 4 (fun _ => .distinct) newTarget NewTargetEnabled (Writes NewTargetEffect) :=
  step_from op4new (by ripsolve)

#read_handler op4weight 4 op 4 case weight := IncentivesModule.dispatch
theorem applyWeight : CaseStepIff ⟨IncentivesModule.dispatch, defaultCpiHandler⟩ 4 (fun _ => .distinct) weight WeightEnabled (Writes WeightEffect) :=
  step_from op4weight (by ripsolve)
end Percolator.Verify.IncentivesOp4
