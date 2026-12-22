import LeanSVM.Verify.DslMultiWrite
import LeanSVM.Verify.DslSubWordAndSize
namespace Percolator.Tiny
open LeanSVM LeanSVM.Input
  LeanSVM.Verify
open LeanSVM.Verify.Query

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
def OFFSET : UInt64 := 24
def OTHER : UInt64 := 8 + 8
def checked (p : Ptr) : SolanaM UInt64 := do
  let a ← loadU64 p OTHER
  pure a
def isOne (a : UInt64) : SolanaM Unit := SolanaM.require (a == 1) 8
def rewritten (p : Ptr) (e : UInt64 := 8) : SolanaM UInt64 := do
  let a ← loadU64 p OTHER
  isOne a
  pure a
def through (p : Ptr) : SolanaM UInt64 := do
  let a ← checked p
  pure (a + 1)

/-- The handlers below have their old text; what they call has not. -/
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
  def bad : UInt64 := 9
end Err
notation "FIELD" => (UInt64.ofNat 24)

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

/-- What follows an `if` is in another function here, and the last store comes after all of it. -/
def firstPart (p : Ptr) (n : UInt64) : SolanaM UInt64 := do
  let (a, b) ← pair p
  if n > 1 then
    SolanaM.require (a > 5) 7
  let mut c := a
  if n > 2 then
    c := b
  if n > 3 then
    storeU64 p 32 c
  return c
def same_continuation (p : Ptr) (n : UInt64) : SolanaM Unit := do
  let c ← firstPart p n
  storeU64 p 16 c

/-- Without the check that follows the `if`. -/
def secondPart (p : Ptr) (n : UInt64) : SolanaM UInt64 := do
  let (a, b) ← pair p
  if n > 1 then
    SolanaM.require (a > 5) 7
  return b
def open_continuation (p : Ptr) (n : UInt64) : SolanaM Unit := do
  let b ← secondPart p n
  storeU64 p 16 b

/-! The accounts through a record on one side, also in the addresses of stores and in what is known. -/
structure Cursor where
  slot : Bool → UInt64

def cursor (p q : Ptr) : Cursor := ⟨fun | true => p | false => q⟩
def recordPart (c : Cursor) : SolanaM Unit := do
  let a ← loadU64 (c.slot true) 8
  storeU64 (c.slot false) 8 a
  if a > 5 then
    storeU64 (c.slot true) 16 a
    log64 a 1 2 3 4
  let b ← loadU64 (c.slot false) 24
  SolanaM.require (b > 1) 7
  storeU64 (c.slot false) 32 b
  log64 b 1 2 3 4
def same_record (p q : Ptr) : SolanaM Unit := recordPart (cursor p q)

def idle_sameText (p : Ptr) : SolanaM Unit := do
  let a ← loadU64 p 8
  storeU64 p 16 a

def same_stores (p q : Ptr) : SolanaM Unit := do
  let a ← loadU64 q 0
  let b ← loadU8 q 9
  let c ← loadU32 q 12
  let d ← loadU32 q 16
  let w ← loadU64 p 0
  storeU64 p 0 ((w &&& ~~~((0xFF : UInt64) <<< 40)) ||| (b.toUInt64 <<< 40))
  storeU64 p 16 a
  storeU64 p 24 (c.toUInt64 ||| (d.toUInt64 <<< 32))
  log64 a 1 2 3 4
  storeU64 p 32 c.toUInt64
def same_zeroFill (p q : Ptr) : SolanaM Unit := do
  let a ← loadU64 q 0
  let b ← loadU8 q 9
  storeU64 p 0 ((77 : UInt64) ||| (b.toUInt64 <<< 32))
  storeU64 p 8 0
  storeU64 p 16 0
  storeU64 p 24 a
  storeU64 p 32 0
  storeU64 p 40 0
  log64 a 1 2 3 4
def open_overlap (p : Ptr) (a : UInt64) (b : UInt32) : SolanaM Unit := do
  storeU32 p 12 b
  storeU64 p 8 a
def open_neighbour (p : Ptr) (b : UInt8) : SolanaM Unit := do
  let w ← loadU64 p 0
  storeU64 p 0 ((w &&& ~~~((0xFFFF : UInt64) <<< 32)) ||| (b.toUInt64 <<< 32))
def open_shortFill (p : Ptr) (a : UInt64) : SolanaM Unit := do
  storeU64 p 0 a
  storeU64 p 8 0
  storeU64 p 16 0
def open_otherAccount (p q : Ptr) (a b : UInt64) : SolanaM Unit := do
  storeU64 q 8 b
  storeU64 p 8 a
def open_readBetween (p q : Ptr) (a : UInt64) : SolanaM Unit := do
  let b ← loadU64 q 0
  storeU64 p 8 a
  storeU64 p 16 b

/-! A value named inside a query. -/
def argQ : Query (Fin 1) 16 UInt64 := do
  let a ← Query.arg 8
  let twice := a * 2
  Query.check (twice > 4 && twice <= (← Query.ixLen)) 7
  return a
def same_queryValue (p : Ptr) (ix : LeanSVM.ByteSlice) : SolanaM Unit := do
  let a ← argQ.run ⟨fun _ => p, ix, p⟩
  storeU64 p 16 a
end Percolator.Tiny
