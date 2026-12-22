import LeanSVM.Input
import LeanSVM.Math
/-!
# SolanaCounter

A small Solana program written in Lean: a counter that only its authority can change.

Accounts, for every instruction: `[authority (signer), counter (writable, owned by this program, 48 bytes)]`.
Counter data: `magic u64 @ 0`, `authority [u8; 32] @ 8`, `count u64 @ 40`.

Instruction data:
* `[0]` initialize. The counter account must sign too, so nobody else can claim it first.
* `[1]` increment
* `[2, amount u64 LE]` add
* `[3]` reset to zero

What each instruction does exactly is stated in `Proofs.lean`.
-/
namespace SolanaCounter
open LeanSVM

@[reducible] def SIZE : UInt64 := 48
@[reducible] def MAGIC : UInt64 := 0x31544E554F434C52
@[reducible] def AUTHORITY : UInt64 := 8
@[reducible] def COUNT : UInt64 := 40

/-- What every instruction requires: the authority signs, and the counter is a writable account of this program. -/
@[inline] def checkAccounts (authority counter pid : Ptr) : SolanaM Unit := do
  SolanaM.require (← AccountView.isSigner authority) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable counter) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr counter) pid) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen counter) == SIZE) Err.invalidAccountData

/-- The counter was initialized, and `authority` is the one it stores. -/
@[inline] def checkAuthority (authority counter : Ptr) : SolanaM Unit := do
  SolanaM.require ((← loadU64 (AccountView.dataPtr counter) 0) == MAGIC) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (AccountView.dataPtr counter + AUTHORITY) (AccountView.keyPtr authority)) Err.illegalOwner

def handleInit (input : Ptr) : SolanaM Unit := do
  let (authority, counter, ix, pid) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  checkAccounts authority counter pid
  SolanaM.require (← AccountView.isSigner counter) Err.missingRequiredSignature
  let d := AccountView.dataPtr counter
  SolanaM.require ((← loadU64 d 0) == 0) Err.invalidAccountData
  storeU64 d 0 MAGIC
  pubkeyCopy (d + AUTHORITY) (AccountView.keyPtr authority)
  storeU64 d COUNT 0

def handleIncrement (input : Ptr) : SolanaM Unit := do
  let (authority, counter, ix, pid) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  checkAccounts authority counter pid
  checkAuthority authority counter
  let d := AccountView.dataPtr counter
  let next ← checkedAdd64 (← loadU64 d COUNT) 1
  storeU64 d COUNT next

def handleAdd (input : Ptr) : SolanaM Unit := do
  let (authority, counter, ix, pid) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len == 9) Err.invalidInstructionData
  checkAccounts authority counter pid
  checkAuthority authority counter
  let d := AccountView.dataPtr counter
  let amount ← loadU64 ix.ptr 1
  let next ← checkedAdd64 (← loadU64 d COUNT) amount
  storeU64 d COUNT next

def handleReset (input : Ptr) : SolanaM Unit := do
  let (authority, counter, ix, pid) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len == 1) Err.invalidInstructionData
  checkAccounts authority counter pid
  checkAuthority authority counter
  storeU64 (AccountView.dataPtr counter) COUNT 0

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← Input.parseStrict2 input Err.invalidArgument
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == 0 then handleInit input
  else if op == 1 then handleIncrement input
  else if op == 2 then handleAdd input
  else if op == 3 then handleReset input
  else SolanaM.fail Err.invalidInstructionData

end SolanaCounter
