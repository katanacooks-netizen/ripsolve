import Percolator.Verify.Ripsolve.Step
import SolanaCounter
/-! For each instruction: exactly when it succeeds (`…Enabled`) and exactly what it then writes (`…Effect`). -/
namespace SolanaCounter.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- The authority signs, and the counter is a writable 48-byte account of this program. -/
@[reducible] def Accounts (x : Query.Inputs (Fin 2)) : Prop :=
  x.signer 0 = true ∧ x.writable 1 = true ∧ (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = 48

/-- The counter is initialized and belongs to this authority. -/
@[reducible] def Authorized (x : Query.Inputs (Fin 2)) : Prop :=
  Accounts x ∧ byteArrayReadU64 (x.acct 1).data 0 = MAGIC ∧ byteArrayReadPubkey (x.acct 1).data 8 = x.key 0

@[reducible] def count (x : Query.Inputs (Fin 2)) : UInt64 := byteArrayReadU64 (x.acct 1).data 40

def InitEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop :=
  x.ix.size = 1 ∧ Accounts x ∧ x.signer 1 = true ∧ byteArrayReadU64 (x.acct 1).data 0 = 0
def InitEffect (x : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) :=
  [put 1 0 MAGIC, putKey 1 8 (x.key 0), put 1 40 0]

def IncrementEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop :=
  x.ix.size = 1 ∧ Authorized x ∧ (count x).toNat + 1 < 2 ^ 64
def IncrementEffect (x : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) := [put 1 40 (count x + 1)]

def AddEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop :=
  x.ix.size = 9 ∧ Authorized x ∧ (count x).toNat + (byteArrayReadU64 x.ix 1).toNat < 2 ^ 64
def AddEffect (x : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) := [put 1 40 (count x + byteArrayReadU64 x.ix 1)]

def ResetEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (_ : Chain) : Prop := x.ix.size = 1 ∧ Authorized x
def ResetEffect (_ : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) := [put 1 40 0]

#read_handler op0 2 op 0 := SolanaCounter.entrypoint
/-- Initialize succeeds exactly for an unused counter that signs, and stores the authority with count 0. -/
theorem init : ExitStepIff ⟨SolanaCounter.entrypoint, defaultCpiHandler⟩ 0 (fun _ => .distinct) (fun _ _ _ => True) InitEnabled none (Writes InitEffect) :=
  step_from op0 (by ripsolve)

#read_handler op1 2 op 1 := SolanaCounter.entrypoint
/-- Increment succeeds exactly for the stored authority without overflow, and only adds one. -/
theorem increment : ExitStepIff ⟨SolanaCounter.entrypoint, defaultCpiHandler⟩ 1 (fun _ => .distinct) (fun _ _ _ => True) IncrementEnabled none (Writes IncrementEffect) :=
  step_from op1 (by ripsolve)

#read_handler op2 2 op 2 := SolanaCounter.entrypoint
/-- Add succeeds exactly for the stored authority without overflow, and only adds the amount. -/
theorem add : ExitStepIff ⟨SolanaCounter.entrypoint, defaultCpiHandler⟩ 2 (fun _ => .distinct) (fun _ _ _ => True) AddEnabled none (Writes AddEffect) :=
  step_from op2 (by ripsolve)

#read_handler op3 2 op 3 := SolanaCounter.entrypoint
/-- Reset succeeds exactly for the stored authority, and only sets the count to zero. -/
theorem reset : ExitStepIff ⟨SolanaCounter.entrypoint, defaultCpiHandler⟩ 3 (fun _ => .distinct) (fun _ _ _ => True) ResetEnabled none (Writes ResetEffect) :=
  step_from op3 (by ripsolve)
end SolanaCounter.Proofs
