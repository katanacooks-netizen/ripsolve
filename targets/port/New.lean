import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslSubWordAndSize
namespace Percolator.Tiny
open LeanSVM LeanSVM.Input
  LeanSVM.Verify

def readBig (p : Ptr) : SolanaM UInt64 := do
  let a ← loadU64 p 8
  SolanaM.require (a > 5) 7
  pure a
def same_helper (p : Ptr) : SolanaM Unit := do
  let a ← readBig p
  storeU64 (DslMultiWrite.vec3 0 1 p 2) 16 (a + 1)

/-- The reads come first, and in another order. -/
def same_readOrder (p : Ptr) : SolanaM Unit := do
  let c ← loadU32 p 32
  let b ← loadU64 p 24
  let a ← readBig p
  SolanaM.require (b > a && c == 1) 8
  storeU64 p 16 (a + b)

/-- One check that always holds, and one that was made before. -/
def same_noCheck (p : Ptr) (len : UInt64) : SolanaM Unit := do
  SolanaM.require (len >= 9 && p > 0) 3
  SolanaM.require (len >= 0) 4
  let a ← loadU64 p 8
  SolanaM.require (len >= 9) 5
  storeU64 p 16 a

/-- Without `b == 1`. -/
def open_droppedCheck (p : Ptr) : SolanaM Unit := do
  let a ← readBig p
  storeU64 p 16 a

/-- Reads offset 24, not 8. -/
def open_field (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 24
  storeU64 p 16 a

/-- `≥`, not `>`. -/
def open_comparison (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  SolanaM.require (a >= 5) 7
  storeU64 p 16 a
end Percolator.Tiny
