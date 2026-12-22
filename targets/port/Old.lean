import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslSubWordAndSize
/-! Before the port. targets/port/run.sh compares each handler with the one of the same name in New.lean. -/
namespace Percolator.Tiny
open LeanSVM LeanSVM.Input
  LeanSVM.Verify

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
end Percolator.Tiny
