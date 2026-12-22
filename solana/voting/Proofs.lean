import Percolator.Verify.Ripsolve.Step
import SolanaVoting
/-! For each instruction but the creation of an empty ballot (it calls the System program, which ripsolve does not support):
exactly when it succeeds (`…Enabled`), and exactly what it then writes (`…Effect`). No other account data changes. -/
namespace SolanaVoting.Proofs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract Percolator Percolator.Audit Ripsolve.Any

/-- The seeds of the one ballot of this wallet in this poll. -/
@[reducible] def ballotSeeds (poll voter : Pubkey) : List UInt8 := u32ToLeBytes BALLOT_TAG ++ pubkeyToBytes poll ++ pubkeyToBytes voter

/-- Account 1 is a poll of this program. -/
@[reducible] def IsPoll (x : Query.Inputs (Fin 3)) : Prop :=
  (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = 192 ∧ byteArrayReadU64 (x.acct 1).data 0 = POLL_MAGIC
/-- When the poll in account 1 closes. -/
@[reducible] def closes (x : Query.Inputs (Fin 3)) : UInt64 := byteArrayReadU64 (x.acct 1).data 40

/-- `[creator, poll]`: both sign, the poll account is unused, it closes in the future, and the question is not empty. -/
def CreateEnabled (x : Query.Inputs (Fin 2)) (_ : Scope) (c : Chain) : Prop :=
  x.ix.size = 137 ∧ x.signer 0 = true ∧ x.signer 1 = true ∧ x.writable 1 = true ∧
  (x.acct 1).owner = x.pid ∧ (x.acct 1).data.size = 192 ∧ byteArrayReadU64 (x.acct 1).data 0 = 0 ∧
  c.unixTimestamp < byteArrayReadU64 x.ix 1 ∧ byteArrayReadU64 x.ix 9 ≠ 0
/-- No votes yet; creator, closing time and question as given. -/
def CreateEffect (x : Query.Inputs (Fin 2)) (_ : Chain) : List (Wr 2) :=
  let q (i : Nat) := byteArrayReadU64 x.ix i
  [put 1 0 POLL_MAGIC, putKey 1 8 (x.key 0), put 1 40 (q 1), put 1 48 0, put 1 56 0,
   put 1 64 (q 9), put 1 72 (q 17), put 1 80 (q 25), put 1 88 (q 33), put 1 96 (q 41), put 1 104 (q 49), put 1 112 (q 57),
   put 1 120 (q 65), put 1 128 (q 73), put 1 136 (q 81), put 1 144 (q 89), put 1 152 (q 97), put 1 160 (q 105),
   put 1 168 (q 113), put 1 176 (q 121), put 1 184 (q 129)]

/-- `[voter, poll, ballot]`: the voter signs, the poll is still open, and the ballot is the one of this voter in this poll
and still empty, so this wallet has not voted. `total` is where the poll counts this choice. -/
def VoteEnabled (total : Nat) (x : Query.Inputs (Fin 3)) (c : Chain) : Prop :=
  x.ix.size = 1 ∧ x.signer 0 = true ∧ x.writable 1 = true ∧ x.writable 2 = true ∧ IsPoll x ∧
  (x.acct 2).owner = x.pid ∧ (x.acct 2).data.size = 80 ∧ byteArrayReadU64 (x.acct 2).data 0 = 0 ∧
  c.unixTimestamp < closes x ∧
  (pda (ballotSeeds (x.key 1) (x.key 0)) x.pid).isSome = true ∧ pdaKey (ballotSeeds (x.key 1) (x.key 0)) x.pid = x.key 2 ∧
  (byteArrayReadU64 (x.acct 1).data total).toNat + 1 < 2 ^ 64

def YesEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop := VoteEnabled 48 x c
/-- One more yes. The ballot records poll, voter and choice, and is not empty anymore. -/
def YesEffect (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) :=
  [put 1 48 (byteArrayReadU64 (x.acct 1).data 48 + 1), put 2 0 BALLOT_MAGIC, putKey 2 8 (x.key 1), putKey 2 40 (x.key 0), put 2 72 1]

def NoEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop := VoteEnabled 56 x c
/-- One more no. The ballot records poll, voter and choice, and is not empty anymore. -/
def NoEffect (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) :=
  [put 1 56 (byteArrayReadU64 (x.acct 1).data 56 + 1), put 2 0 BALLOT_MAGIC, putKey 2 8 (x.key 1), putKey 2 40 (x.key 0), put 2 72 2]

/-- `[voter, poll, ballot]`: the poll is over, and the ballot is a filled one of this voter, who signs, in this poll. -/
def ReclaimEnabled (x : Query.Inputs (Fin 3)) (_ : Scope) (c : Chain) : Prop :=
  x.ix.size = 1 ∧ x.signer 0 = true ∧ x.writable 0 = true ∧ x.writable 2 = true ∧ IsPoll x ∧
  (x.acct 2).owner = x.pid ∧ (x.acct 2).data.size = 80 ∧ byteArrayReadU64 (x.acct 2).data 0 = BALLOT_MAGIC ∧
  byteArrayReadPubkey (x.acct 2).data 8 = x.key 1 ∧ byteArrayReadPubkey (x.acct 2).data 40 = x.key 0 ∧
  closes x ≤ c.unixTimestamp ∧ (x.acct 0).lamports.toNat + (x.acct 2).lamports.toNat < 2 ^ 64
def ReclaimEffect (_ : Query.Inputs (Fin 3)) (_ : Chain) : List (Wr 3) := [put 2 0 CLOSED_MAGIC]
/-- The whole deposit goes to the voter, so the ballot is gone. The poll is not touched. -/
def ReclaimPayments (x : Query.Inputs (Fin 3)) (_ : Chain) : List (Pay 3) := [⟨2, 0, (x.acct 2).lamports⟩]

#read_handler op0 2 op 0 := SolanaVoting.entrypoint
theorem createPoll : ExitStepIff ⟨SolanaVoting.entrypoint, defaultCpiHandler⟩ 0 (fun _ => .distinct) (fun _ _ _ => True) CreateEnabled none (Writes CreateEffect) :=
  step_from op0 (by ripsolve)

#read_handler op2 3 op 2 := SolanaVoting.entrypoint
theorem voteYes : ExitStepIff ⟨SolanaVoting.entrypoint, defaultCpiHandler⟩ 2 (fun _ => .distinct) (fun _ _ _ => True) YesEnabled none (Writes YesEffect) :=
  step_from op2 (by ripsolve)

#read_handler op3 3 op 3 := SolanaVoting.entrypoint
theorem voteNo : ExitStepIff ⟨SolanaVoting.entrypoint, defaultCpiHandler⟩ 3 (fun _ => .distinct) (fun _ _ _ => True) NoEnabled none (Writes NoEffect) :=
  step_from op3 (by ripsolve)

#read_handler op4 3 op 4 := SolanaVoting.entrypoint
theorem reclaim : ExitStepIff ⟨SolanaVoting.entrypoint, defaultCpiHandler⟩ 4 (fun _ => .distinct) (fun _ _ _ => True) ReclaimEnabled none (WritesPays ReclaimEffect ReclaimPayments) :=
  step_from op4 (by ripsolve)
end SolanaVoting.Proofs
