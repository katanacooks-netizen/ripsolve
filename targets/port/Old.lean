import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslSubWordAndSize
/-! Before the port. targets/port/run.sh compares each handler with the one of the same name in New.lean. -/
namespace Percolator.Tiny
open LeanSVM LeanSVM.Input
  LeanSVM.Verify
open LeanSVM.Verify.Query

def same_helper (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  SolanaM.require (a > 5) 7
  storeU64 p 16 (a + 1)

def same_readOrder (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  SolanaM.require (a > 5) 7
  let b ← loadU64 p 24
  let c ← loadU32 p 32
  SolanaM.require (b > a && c == 1) 8
  storeU64 p 16 (a + b)

def same_noCheck (p : Ptr) (len : UInt64) : SolanaM Unit := do
  SolanaM.require (len >= 9 && p > 0) 3
  let a ← loadU64 p 8
  storeU64 p 16 a

def open_droppedCheck (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  SolanaM.require (a > 5) 7
  let b ← loadU64 p 24
  SolanaM.require (b == 1) 8
  storeU64 p 16 a

def open_field (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  storeU64 p 16 a

def open_comparison (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  SolanaM.require (a > 5) 7
  storeU64 p 16 a
def OFFSET : UInt64 := 8
def OTHER : UInt64 := 16
def checked (p : Ptr) : SolanaM UInt64 := do
  let a ← loadU64 p OTHER
  SolanaM.require (a == 1) 8
  pure a
def rewritten (p : Ptr) (e : UInt64 := 8) : SolanaM UInt64 := do
  let a ← loadU64 p OTHER
  SolanaM.require (a == 1) 8
  pure a
def through (p : Ptr) : SolanaM UInt64 := do
  let a ← checked p
  pure (a + 1)

def open_helperLostCheck (p : Ptr) : SolanaM Unit := do
  let a ← checked p
  storeU64 p 16 a

def open_helperOfHelper (p : Ptr) : SolanaM Unit := do
  let a ← through p
  storeU64 p 16 a

def open_constant (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p OFFSET
  storeU64 p 16 a

def same_helperRewritten (p : Ptr) : SolanaM Unit := do
  let a ← rewritten p
  storeU64 p 16 a

namespace Err
  def bad : UInt64 := 8
end Err
notation "FIELD" => (UInt64.ofNat 8)

def open_errorCode (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  SolanaM.require (a == 1) Err.bad

def open_notation (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p FIELD
  storeU64 p 16 a

def pair (p : Ptr) : SolanaM (UInt64 × UInt64) := do
  let a ← loadU64 p 8
  let b ← loadU64 p 24
  return (a, b)

def same_continuation (p : Ptr) (n : UInt64) : SolanaM Unit := do
  let (a, b) ← pair p
  if n > 1 then
    SolanaM.require (a > 5) 7
  let mut c := a
  if n > 2 then
    c := b
  if n > 3 then
    storeU64 p 32 c
  storeU64 p 16 c

def open_continuation (p : Ptr) (n : UInt64) : SolanaM Unit := do
  let (a, b) ← pair p
  if n > 1 then
    SolanaM.require (a > 5) 7
  SolanaM.require (b == 1) 8
  storeU64 p 16 b

/-! The accounts through a record on one side, also in the addresses of stores and in what is known. -/
structure Cursor where
  slot : Bool → UInt64

def same_record (p q : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  storeU64 q 8 a
  if a > 5 then
    storeU64 p 16 a
    log64 a 1 2 3 4
  let b ← loadU64 q 24
  SolanaM.require (b > 1) 7
  storeU64 q 32 b
  log64 b 1 2 3 4

def idle_sameText (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  storeU64 p 16 a
end Percolator.Tiny
