import LeanSVM.Input
import LeanSVM.Math
import LeanSVM.Token2022
/-!
# SolanaVoting

Public yes/no polls. Anyone can open a poll; every wallet has one vote in it, which is public and final.
One vote per wallet is not one vote per person: anyone can have many wallets.

Poll (192 bytes): `magic u64 @ 0`, `creator @ 8`, `closes u64 (unix seconds) @ 40`, `yes u64 @ 48`, `no u64 @ 56`,
`question [u8; 128] @ 64` (UTF-8, zero padded).

Ballot (80 bytes): `magic u64 @ 0`, `poll @ 8`, `voter @ 40`, `choice u64 @ 72` (1 yes, 2 no). It lives at the program
address of `["BALT", poll, voter]`, so there is one for each wallet and poll. All zero until the vote.

Instructions:
* `[0, closes u64, question [128]]` on `[creator (S), poll (S, W)]`: open a poll
* `[1, lamports u64, poll [32], voter [32]]` on `[payer (S, W), ballot (W), system program]`: create an empty ballot
* `[2]` vote yes, `[3]` vote no, on `[voter (S), poll (W), ballot (W)]`
* `[4]` on `[voter (S, W), poll, ballot (W)]`: once the poll is over, take back the deposit of the ballot
-/
namespace SolanaVoting
open LeanSVM

@[reducible] def POLL_SIZE : UInt64 := 192
@[reducible] def POLL_MAGIC : UInt64 := 0x31304C4C4F505652
@[reducible] def BALLOT_SIZE : UInt64 := 80
@[reducible] def BALLOT_MAGIC : UInt64 := 0x31304C4C41425652
@[reducible] def CLOSED_MAGIC : UInt64 := 0xFFFFFFFFFFFFFFFF
/-- "BALT" -/
@[reducible] def BALLOT_TAG : UInt32 := 0x544C4142

namespace VErr
abbrev pollClosed : UInt64 := 1
abbrev alreadyVoted : UInt64 := 2
abbrev pollStillOpen : UInt64 := 3
abbrev wrongBallot : UInt64 := 4
abbrev badQuestion : UInt64 := 5
abbrev badClosingTime : UInt64 := 6
end VErr

/-- The time of the block, in unix seconds. -/
@[inline] def now : SolanaM UInt64 := do
  let buf ← stackAlloc 40
  SolanaM.require ((← sysGetClock buf) == 0) Err.unsupportedSysvar
  loadU64 buf 32

/-- The address of `["BALT", poll, voter]`. In the 104-byte result: the bump at 4, four seeds from 8 on (the bump is the
fourth), the address at 72. Same layout as `derivePda` in percolator-lean. -/
@[inline] def ballotAddress (poll voter pid : Ptr) : SolanaM Ptr := do
  let buf ← stackAlloc 104
  storeU32 buf 0 BALLOT_TAG
  storeU64 buf 8 buf
  storeU64 buf 16 4
  storeU64 buf 24 poll
  storeU64 buf 32 32
  storeU64 buf 40 voter
  storeU64 buf 48 32
  storeU64 buf 56 (buf + 4)
  storeU64 buf 64 1
  let rc ← tryFindProgramAddress (buf + 8) 3 pid (buf + 72) (buf + 4)
  SolanaM.require (rc == 0) VErr.wrongBallot
  return buf

/-- `acc` is an account of this program with this size. -/
@[inline] def checkOwned (acc pid : Ptr) (size : UInt64) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen acc) == size) Err.invalidAccountData

@[inline] def checkPoll (poll pid : Ptr) : SolanaM Unit := do
  checkOwned poll pid POLL_SIZE
  SolanaM.require ((← loadU64 (AccountView.dataPtr poll) 0) == POLL_MAGIC) Err.uninitializedAccount

def handleCreatePoll (input : Ptr) : SolanaM Unit := do
  let (creator, poll, ix, pid) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len == 137) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner creator) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isSigner poll) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable poll) Err.invalidAccountData
  checkOwned poll pid POLL_SIZE
  let d := AccountView.dataPtr poll
  SolanaM.require ((← loadU64 d 0) == 0) Err.accountAlreadyInitialized
  let closes ← loadU64 ix.ptr 1
  SolanaM.require (closes > (← now)) VErr.badClosingTime
  SolanaM.require ((← loadU64 ix.ptr 9) != 0) VErr.badQuestion
  storeU64 d 0 POLL_MAGIC
  pubkeyCopy (d + 8) (AccountView.keyPtr creator)
  storeU64 d 40 closes
  storeU64 d 48 0
  storeU64 d 56 0
  storeU64 d 64 (← loadU64 ix.ptr 9)
  storeU64 d 72 (← loadU64 ix.ptr 17)
  storeU64 d 80 (← loadU64 ix.ptr 25)
  storeU64 d 88 (← loadU64 ix.ptr 33)
  storeU64 d 96 (← loadU64 ix.ptr 41)
  storeU64 d 104 (← loadU64 ix.ptr 49)
  storeU64 d 112 (← loadU64 ix.ptr 57)
  storeU64 d 120 (← loadU64 ix.ptr 65)
  storeU64 d 128 (← loadU64 ix.ptr 73)
  storeU64 d 136 (← loadU64 ix.ptr 81)
  storeU64 d 144 (← loadU64 ix.ptr 89)
  storeU64 d 152 (← loadU64 ix.ptr 97)
  storeU64 d 160 (← loadU64 ix.ptr 105)
  storeU64 d 168 (← loadU64 ix.ptr 113)
  storeU64 d 176 (← loadU64 ix.ptr 121)
  storeU64 d 184 (← loadU64 ix.ptr 129)

/-- Only makes room: 80 zero bytes at the one address for this poll and voter. The vote checks everything else. -/
def handleCreateBallot (input : Ptr) : SolanaM Unit := do
  let (payer, ballot, sysProg, ix, pid) ← Input.parseStrict3 input Err.invalidArgument
  SolanaM.require (ix.len == 73) Err.invalidInstructionData
  CPI.checkSystemProg sysProg
  let lamports ← loadU64 ix.ptr 1
  let buf ← ballotAddress (ix.ptr + 9) (ix.ptr + 41) pid
  SolanaM.require (← pubkeyEq (buf + 72) (AccountView.keyPtr ballot)) VErr.wrongBallot
  if lamports > 0 then
    CPI.systemTransfer sysProg payer ballot lamports
  Token2022.systemAllocateWithSeeds sysProg ballot BALLOT_SIZE (buf + 8) 4
  Token2022.systemAssignWithSeeds sysProg ballot pid (buf + 8) 4

/-- One vote: one more in the poll's `total` (yes or no), and the ballot is filled in for good. -/
@[inline] def vote (input : Ptr) (total choice : UInt64) : SolanaM Unit := do
  let (voter, poll, ballot, ix, pid) ← Input.parseStrict3 input Err.invalidArgument
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable poll) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ballot) Err.invalidAccountData
  checkPoll poll pid
  checkOwned ballot pid BALLOT_SIZE
  let p := AccountView.dataPtr poll
  let b := AccountView.dataPtr ballot
  SolanaM.require ((← loadU64 b 0) == 0) VErr.alreadyVoted
  let closes ← loadU64 p 40
  SolanaM.require ((← now) < closes) VErr.pollClosed
  let buf ← ballotAddress (AccountView.keyPtr poll) (AccountView.keyPtr voter) pid
  SolanaM.require (← pubkeyEq (buf + 72) (AccountView.keyPtr ballot)) VErr.wrongBallot
  let next ← checkedAdd64 (← loadU64 p total) 1
  storeU64 p total next
  storeU64 b 0 BALLOT_MAGIC
  pubkeyCopy (b + 8) (AccountView.keyPtr poll)
  pubkeyCopy (b + 40) (AccountView.keyPtr voter)
  storeU64 b 72 choice

def handleVoteYes (input : Ptr) : SolanaM Unit := vote input 48 1
def handleVoteNo (input : Ptr) : SolanaM Unit := vote input 56 2

/-- After the poll is over, the ballot's lamports go back to its voter and the ballot is gone. No vote is counted then
anymore, so this does not allow a second vote. -/
def handleReclaim (input : Ptr) : SolanaM Unit := do
  let (voter, poll, ballot, ix, pid) ← Input.parseStrict3 input Err.invalidArgument
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  SolanaM.require (← AccountView.isSigner voter) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable voter) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable ballot) Err.invalidAccountData
  checkPoll poll pid
  checkOwned ballot pid BALLOT_SIZE
  let b := AccountView.dataPtr ballot
  SolanaM.require ((← loadU64 b 0) == BALLOT_MAGIC) Err.uninitializedAccount
  SolanaM.require (← pubkeyEq (b + 8) (AccountView.keyPtr poll)) VErr.wrongBallot
  SolanaM.require (← pubkeyEq (b + 40) (AccountView.keyPtr voter)) VErr.wrongBallot
  let closes ← loadU64 (AccountView.dataPtr poll) 40
  SolanaM.require (closes <= (← now)) VErr.pollStillOpen
  let deposit ← AccountView.lamports ballot
  let balance ← AccountView.lamports voter
  AccountView.setLamports voter (← checkedAdd64 balance deposit)
  AccountView.setLamports ballot 0
  storeU64 b 0 CLOSED_MAGIC

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleCreatePoll input
  else if op == 1 then handleCreateBallot input
  else if op == 2 then handleVoteYes input
  else if op == 3 then handleVoteNo input
  else if op == 4 then handleReclaim input
  else SolanaM.fail Err.invalidInstructionData

end SolanaVoting
